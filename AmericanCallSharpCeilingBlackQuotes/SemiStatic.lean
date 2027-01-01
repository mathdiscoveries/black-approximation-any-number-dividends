/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallSharpCeilingBlackQuotes.Primal
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Semi-static superhedges

The remark at the end of Section 3 of the written proof. A semi-static hedge holds fixed amounts of
cash, of the stock and of the European calls, and it trades the stock at the exercise dates. For
strikes `0 < k 0 ≤ … ≤ k n`, each pair `(s, w)` with the condition (H) and `s ≤ 1` gives a
superhedge, whose trades all take place after exercise (`IsHedge.isSuperhedge`). If the strikes
increase strictly and all European prices are equal to `b > 0`, a cheapest superhedge has this form
(`exists_cheapest_superhedge`). No compared theorem uses this file.
-/

@[expose] public section

open MeasureTheory

namespace AmericanCallSharpCeilingBlackQuotes

universe u

/-- A semi-static superhedge of the American call with strikes `k`. It holds `c` units of cash, `s`
units of the stock and `w l` calls of each exercise date `l`, all fixed at time `0`. It also holds
`h i j x` further units of the stock from exercise date `j` to the next one, where `x` lists the
prices at the exercise dates and `i` is the date of exercise. The first condition on `h` says that
this number depends only on what is known at date `j`: the prices up to then, and the date of
exercise if it is not after `j`. The second condition says that on every nonnegative path, and for
every date of exercise, the hedge pays at least the exercise value. The amounts may be negative. -/
def IsSuperhedge {n : ℕ} (k : Fin (n + 1) → ℝ) (c s : ℝ) (w : Fin (n + 1) → ℝ) : Prop :=
  ∃ h : Fin (n + 1) → Fin n → (Fin (n + 1) → ℝ) → ℝ,
    (∀ i i' j x x', (∀ l ≤ j.castSucc, x l = x' l) →
      (i = i' ∨ (j.castSucc < i ∧ j.castSucc < i')) → h i j x = h i' j x') ∧
    ∀ i x, (∀ l, 0 ≤ x l) → max (x i - k i) 0 ≤
      c + s * x (Fin.last n) + ∑ l, w l * max (x l - k l) 0 +
        ∑ j : Fin n, h i j x * (x j.succ - x j.castSucc)

/-- The calls of the hedge `(s, w)`: `w l` calls of each date `l` before the last one, and `1 - s`
calls of the last date. -/
noncomputable def allCalls {n : ℕ} (s : ℝ) (w : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) w (1 - s)

theorem sum_allCalls {n : ℕ} (s : ℝ) (w : Fin n → ℝ) (f : Fin (n + 1) → ℝ) :
    ∑ l, allCalls s w l * f l = ∑ l : Fin n, w l * f l.castSucc + (1 - s) * f (Fin.last n) := by
  rw [Fin.sum_univ_castSucc]
  simp only [allCalls, Fin.snoc_castSucc, Fin.snoc_last]

/-- The gain of one unit of stock that is held from date `i` to date `l`. -/
theorem sum_steps {n : ℕ} (x : Fin (n + 1) → ℝ) {i l : Fin (n + 1)} (hil : i ≤ l) :
    ∑ j : Fin n, (if i ≤ j.castSucc ∧ j.castSucc < l then x j.succ - x j.castSucc else 0) =
      x l - x i := by
  have h1 := tailSum_sub x i
  have h2 := tailSum_sub x l
  rw [tailSum, Finset.sum_filter] at h1 h2
  have h3 : x l - x i = (x (Fin.last n) - x i) - (x (Fin.last n) - x l) := by ring
  rw [h3, ← h1, ← h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h4 : l ≤ j.castSucc
  · rw [ite_eq_right fun h => absurd h.2 (not_lt.2 h4), ite_eq_left (hil.trans h4),
      ite_eq_left h4, sub_self]
  · rw [ite_eq_right h4, sub_zero]
    by_cases h5 : i ≤ j.castSucc
    · rw [ite_eq_left ⟨h5, not_le.1 h4⟩, ite_eq_left h5]
    · rw [ite_eq_right fun h => h5 h.1, ite_eq_right h5]

/-- "Lemma 5 gives a superhedge." The trades are those of the written proof: at the date `i` of
exercise the `s` units of stock are sold, and one more unit is sold until date `l` for each call held
with `l ≥ i` and strike below the price. -/
theorem IsHedge.isSuperhedge {n : ℕ} {k : Fin (n + 1) → ℝ} (hk : Monotone k) (hk0 : 0 < k 0) {s : ℝ}
    {w : Fin n → ℝ} (hw : IsHedge k s w) (hs1 : s ≤ 1) : IsSuperhedge k 0 s (allCalls s w) := by
  have hW : ∀ l, 0 ≤ allCalls s w l := by
    intro l
    induction l using Fin.lastCases with
    | last => simpa [allCalls] using hs1
    | cast l => simpa [allCalls] using hw.w_nonneg l
  refine ⟨fun i j x => if i ≤ j.castSucc then
      -(s + ∑ l, if j.castSucc < l ∧ k l < x i then allCalls s w l else 0) else 0, ?_, ?_⟩
  · intro i i' j x x' hx hi
    dsimp only
    rcases hi with rfl | ⟨h1, h2⟩
    · by_cases h : i ≤ j.castSucc
      · rw [ite_eq_left h, ite_eq_left h, hx i h]
      · rw [ite_eq_right h, ite_eq_right h]
    · rw [ite_eq_right (not_le.2 h1), ite_eq_right (not_le.2 h2)]
  · intro i x hx
    have hgain : ∑ j : Fin n, (if i ≤ j.castSucc then
        -(s + ∑ l, if j.castSucc < l ∧ k l < x i then allCalls s w l else 0) else 0) *
          (x j.succ - x j.castSucc) =
        -(s * (x (Fin.last n) - x i)) -
          ∑ l, if i ≤ l ∧ k l < x i then allCalls s w l * (x l - x i) else 0 := by
      have e1 : ∀ j : Fin n, (if i ≤ j.castSucc then
          -(s + ∑ l, if j.castSucc < l ∧ k l < x i then allCalls s w l else 0) else 0) *
            (x j.succ - x j.castSucc) =
          -(s * (if i ≤ j.castSucc ∧ j.castSucc < Fin.last n then x j.succ - x j.castSucc else 0)) -
            ∑ l, (if k l < x i then allCalls s w l else 0) *
              (if i ≤ j.castSucc ∧ j.castSucc < l then x j.succ - x j.castSucc else 0) := by
        intro j
        by_cases h : i ≤ j.castSucc
        · rw [ite_eq_left h, ite_eq_left ⟨h, Fin.castSucc_lt_last j⟩, neg_mul, add_mul, neg_add,
            Finset.sum_mul, ← sub_eq_add_neg]
          congr 1
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases h1 : j.castSucc < l <;> by_cases h2 : k l < x i <;> simp [h, h1, h2]
        · simp [h]
      rw [Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum, sum_steps x (Fin.le_last i), Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.mul_sum]
      by_cases h : i ≤ l
      · rw [sum_steps x h]
        by_cases h2 : k l < x i <;> simp [h, h2]
      · rw [Finset.sum_eq_zero fun j _ => ite_eq_right fun h1 => h (h1.1.trans h1.2.le), mul_zero,
          ite_eq_right fun h1 => h h1.1]
    have hcall : ∀ l, (if i ≤ l then allCalls s w l * max (x i - k l) 0 else 0) ≤
        allCalls s w l * max (x l - k l) 0 -
          (if i ≤ l ∧ k l < x i then allCalls s w l * (x l - x i) else 0) := by
      intro l
      have h0 := mul_nonneg (hW l) (le_max_right (x l - k l) 0)
      by_cases h1 : i ≤ l
      · by_cases h2 : k l < x i
        · rw [ite_eq_left h1, ite_eq_left ⟨h1, h2⟩, max_eq_left (by linarith : 0 ≤ x i - k l)]
          have h3 := mul_le_mul_of_nonneg_left (le_max_left (x l - k l) 0) (hW l)
          linarith
        · rw [ite_eq_left h1, ite_eq_right fun h => h2 h.2,
            max_eq_right (by linarith : x i - k l ≤ 0)]
          linarith
      · rw [ite_eq_right h1, ite_eq_right fun h => h1 h.1]
        linarith
    have hsum := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hcall l
    rw [Finset.sum_sub_distrib] at hsum
    have hsplit : ∑ l, (if i ≤ l then allCalls s w l * max (x i - k l) 0 else 0) =
        ∑ l : Fin n with i ≤ l.castSucc, w l * max (x i - k l.castSucc) 0 +
          (1 - s) * max (x i - k (Fin.last n)) 0 := by
      rw [Fin.sum_univ_castSucc, ite_eq_left (Fin.le_last i), Finset.sum_filter]
      simp only [allCalls, Fin.snoc_castSucc, Fin.snoc_last]
    have hcov := hw.covers hk hk0 hs1 i (hx i)
    rw [hsplit] at hsum
    rw [hgain]
    linarith

/-- A position of no value is not a superhedge: on a path that stays above the first strike, no trade
gains anything. So `IsSuperhedge` does not hold for every position. -/
theorem not_isSuperhedge_zero {n : ℕ} {k : Fin (n + 1) → ℝ} (hk0 : 0 < k 0) :
    ¬ IsSuperhedge k 0 0 (fun _ => 0) := by
  rintro ⟨h, -, hcover⟩
  have h1 := hcover 0 (fun _ => k 0 + 1) fun _ => by linarith
  simp only [sub_self, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, add_sub_cancel_left] at h1
  exact absurd h1 (not_le.2 (by simp))

/-- The trades after exercise are needed in general. For `s = 1` and `w = 0` the condition (H) holds,
and if the price falls to `0` after a profitable exercise at the first date, the position without
trades is worth `0`. -/
theorem exists_untraded_shortfall {n : ℕ} (hn : 0 < n) {k : Fin (n + 1) → ℝ} (hk : Monotone k)
    (hk0 : 0 < k 0) : IsHedge k 1 (fun _ => 0) ∧ ∃ x : Fin (n + 1) → ℝ, (∀ l, 0 ≤ x l) ∧
      1 * x (Fin.last n) + ∑ l, allCalls 1 (fun _ : Fin n => 0) l * max (x l - k l) 0 = 0 ∧
      0 < max (x 0 - k 0) 0 := by
  refine ⟨⟨zero_le_one, fun _ => le_rfl, fun i j _ => ?_⟩,
    fun l => if l = 0 then k 0 + 1 else 0, fun l => ?_, ?_, ?_⟩
  · have := hk0.trans_le (hk (Fin.zero_le i))
    simp only [mul_zero, Finset.sum_const_zero]
    linarith
  · dsimp only
    split_ifs
    · linarith
    · exact le_rfl
  · rw [sum_allCalls]
    have : Fin.last n ≠ 0 := (Fin.pos_iff_ne_zero.1 (Fin.lt_def.2 hn))
    simp [this]
  · simp

/-- The example in the closing remark of the written proof: strikes `90`, `95` and `100`, `s = 1/20`
and `w = (1/2, 0)`. The condition (H) holds. On the path `(95, 0, 0)` the position without trades
pays `5/2`, and exercise at the first date pays `5`. -/
theorem untraded_example : IsHedge ![90, 95, 100] (1 / 20) ![1 / 2, 0] ∧
    1 / 20 * (![95, 0, 0] : Fin 3 → ℝ) 2 + ∑ l, allCalls (1 / 20) ![1 / 2, 0] l *
      max ((![95, 0, 0] : Fin 3 → ℝ) l - (![90, 95, 100] : Fin 3 → ℝ) l) 0 = 5 / 2 ∧
    max ((![95, 0, 0] : Fin 3 → ℝ) 0 - (![90, 95, 100] : Fin 3 → ℝ) 0) 0 = 5 := by
  refine ⟨⟨by norm_num, fun l => ?_, fun i j hij => ?_⟩, ?_, ?_⟩
  · fin_cases l <;> norm_num
  · rw [Finset.sum_filter, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | norm_num [Fin.le_def, Fin.lt_def]
  · rw [sum_allCalls, Fin.sum_univ_two]
    norm_num [Fin.last]
  · norm_num

namespace Market

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {F₀ : ℝ}

/-- On a finite sample space, the number of units held from date `j` on is known at date `j`. -/
theorem measurable_holding (M : Market.{u} μ n F₀) [Finite Ω] {τ : Ω → Fin (n + 1)}
    (hτ : M.IsExerciseRule τ) {h : Fin (n + 1) → Fin n → (Fin (n + 1) → ℝ) → ℝ}
    (hh : ∀ i i' j x x', (∀ l ≤ j.castSucc, x l = x' l) →
      (i = i' ∨ (j.castSucc < i ∧ j.castSucc < i')) → h i j x = h i' j x') (j : Fin n) :
    Measurable[M.ℱ j.castSucc.succ] fun ω => h (τ ω) j fun l => M.F l.succ ω := by
  intro S _
  let A : Ω → Set Ω := fun ω =>
    (⋂ l : Fin (n + 1), ⋂ _ : l ≤ j.castSucc, M.F l.succ ⁻¹' {M.F l.succ ω}) ∩
      ⋂ i : Fin (n + 1), ⋂ _ : i ≤ j.castSucc, {ω' | τ ω' ≤ i ↔ τ ω ≤ i}
  have hA : ∀ ω, MeasurableSet[M.ℱ j.castSucc.succ] (A ω) := by
    intro ω
    refine @MeasurableSet.inter _ (M.ℱ j.castSucc.succ) _ _ ?_ ?_
    · refine @MeasurableSet.iInter _ _ (M.ℱ j.castSucc.succ) _ _ fun l =>
        @MeasurableSet.iInter _ _ (M.ℱ j.castSucc.succ) _ _ fun hl => ?_
      exact M.ℱ.mono (Fin.succ_le_succ_iff.2 hl) _
        ((M.martingale.1 l.succ).measurable (measurableSet_singleton _))
    · refine @MeasurableSet.iInter _ _ (M.ℱ j.castSucc.succ) _ _ fun i =>
        @MeasurableSet.iInter _ _ (M.ℱ j.castSucc.succ) _ _ fun hi => ?_
      have h1 := M.ℱ.mono (Fin.succ_le_succ_iff.2 hi) _ (hτ i)
      by_cases h2 : τ ω ≤ i
      · have e : {ω' | τ ω' ≤ i ↔ τ ω ≤ i} = {ω' | τ ω' ≤ i} := by
          ext ω'
          simp [h2]
        rw [e]
        exact h1
      · have e : {ω' | τ ω' ≤ i ↔ τ ω ≤ i} = {ω' | τ ω' ≤ i}ᶜ := by
          ext ω'
          simp [h2]
        rw [e]
        exact @MeasurableSet.compl _ _ (M.ℱ j.castSucc.succ) h1
  have hconst : ∀ ω, ∀ ω' ∈ A ω, h (τ ω') j (fun l => M.F l.succ ω') =
      h (τ ω) j fun l => M.F l.succ ω := by
    intro ω ω' hω
    simp only [A, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_ofPred_eq] at hω
    refine hh _ _ j _ _ (fun l hl => hω.1 l hl) ?_
    rcases le_or_gt (τ ω) j.castSucc with h1 | h1
    · have h2 := (hω.2 _ h1).2 le_rfl
      exact Or.inl (le_antisymm h2 ((hω.2 _ (h2.trans h1)).1 le_rfl))
    · refine Or.inr ⟨?_, h1⟩
      by_contra h2
      exact absurd ((hω.2 _ le_rfl).1 (not_lt.1 h2)) (not_le.2 h1)
  have e : (fun ω => h (τ ω) j fun l => M.F l.succ ω) ⁻¹' S =
      ⋃ ω : Ω, ⋃ _ : h (τ ω) j (fun l => M.F l.succ ω) ∈ S, A ω := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop]
    constructor
    · intro hω
      refine ⟨ω, hω, ?_⟩
      simp [A]
    · rintro ⟨ω', h1, h2⟩
      rw [hconst ω' ω h2]
      exact h1
  rw [e]
  exact @MeasurableSet.iUnion _ _ (M.ℱ j.castSucc.succ) _ _ fun ω =>
    @MeasurableSet.iUnion _ _ (M.ℱ j.castSucc.succ) _ _ fun _ => hA ω

/-- "Trading `F` has mean gain `0`", for an amount that is known at the earlier of two times. -/
theorem integral_mul_sub_eq_zero (M : Market.{u} μ n F₀) [Finite Ω] [MeasurableSingletonClass Ω]
    {i j : Fin (n + 2)} (hij : i ≤ j) {g : Ω → ℝ} (hg : Measurable[M.ℱ i] g) :
    ∫ ω, g ω * (M.F j ω - M.F i ω) ∂μ = 0 := by
  have := M.prob
  have hle := M.ℱ.le i
  have h1 : μ[M.F j - M.F i | M.ℱ i] =ᵐ[μ] 0 := by
    have h2 := condExp_sub (M.martingale.integrable j) (M.martingale.integrable i) (M.ℱ i)
    have h3 := M.martingale.2 i j hij
    have h4 : μ[M.F i | M.ℱ i] = M.F i :=
      condExp_of_stronglyMeasurable hle (M.martingale.1 i) (M.martingale.integrable i)
    filter_upwards [h2, h3] with ω h5 h6
    rw [h5, Pi.sub_apply, h6, h4, sub_self]
    rfl
  have h2 := condExp_mul_of_stronglyMeasurable_left (μ := μ) (m := M.ℱ i) (f := g)
    (g := M.F j - M.F i) hg.stronglyMeasurable Integrable.of_finite Integrable.of_finite
  have h3 := integral_condExp (μ := μ) (f := g * (M.F j - M.F i)) hle
  have h4 : ∫ ω, (μ[g * (M.F j - M.F i) | M.ℱ i]) ω ∂μ = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ)), integral_zero]
    filter_upwards [h1, h2] with ω h5 h6
    rw [h6, Pi.mul_apply, h5, Pi.zero_apply, mul_zero]
  exact h3.symm.trans h4

/-- On a finite sample space, the cost of any semi-static superhedge is at least the American
price. -/
theorem american_le_superhedge (M : Market.{u} μ n F₀) [Finite Ω] [MeasurableSingletonClass Ω]
    {k : Fin (n + 1) → ℝ} {c s : ℝ} {w : Fin (n + 1) → ℝ} (hw : IsSuperhedge k c s w) :
    M.american k ≤ c + s * F₀ + ∑ l, w l * M.european k l := by
  have := M.prob
  obtain ⟨h, hh, hcover⟩ := hw
  refine (M.isLUB_american k).2 ?_
  rintro _ ⟨τ, hτ, rfl⟩
  have hint : ∀ f : Ω → ℝ, Integrable f μ := fun f => Integrable.of_finite
  have hgain : ∫ ω, ∑ j : Fin n, h (τ ω) j (fun l => M.F l.succ ω) *
      (M.F j.succ.succ ω - M.F j.castSucc.succ ω) ∂μ = 0 := by
    rw [integral_finsetSum _ fun j _ => hint _]
    exact Finset.sum_eq_zero fun j _ => M.integral_mul_sub_eq_zero
      (Fin.succ_le_succ_iff.2 (Fin.castSucc_lt_succ (i := j)).le) (M.measurable_holding hτ hh j)
  calc M.payoff k τ ≤ ∫ ω, (c + s * M.F (Fin.last n).succ ω +
        ∑ l, w l * max (M.F l.succ ω - k l) 0 +
        ∑ j : Fin n, h (τ ω) j (fun l => M.F l.succ ω) *
          (M.F j.succ.succ ω - M.F j.castSucc.succ ω)) ∂μ := by
        refine integral_mono_ae (hint _) (hint _) ?_
        filter_upwards [ae_all_iff.2 M.nonneg] with ω hω
        exact hcover (τ ω) (fun l => M.F l.succ ω) fun l => hω l.succ
    _ = c + s * F₀ + ∑ l, w l * M.european k l := by
        rw [integral_add (hint _) (hint _), hgain, add_zero, integral_add (hint _) (hint _),
          integral_add (hint _) (hint _), integral_const, integral_const_mul, M.integral_eq,
          integral_finsetSum _ fun l _ => hint _]
        simp only [integral_const_mul, european, probReal_univ, one_smul]

/-- "Then `b ≥ F₀ - K_1` by Jensen, and `b < F₀`", for positive strikes. -/
theorem equal_quotes_bounds (M : Market.{u} μ n F₀) {k : Fin (n + 1) → ℝ} (hk0 : 0 < k 0) {b : ℝ}
    (hb : 0 < b) (hE : ∀ i, M.european k i = b) : F₀ - k 0 ≤ b ∧ b < F₀ := by
  have := M.prob
  have hF := M.martingale.integrable (Fin.succ 0)
  have hC := M.integrable_call (Fin.succ 0) (k 0)
  have hmean := M.integral_eq (Fin.succ 0)
  have hE0 : ∫ ω, max (M.F (Fin.succ 0) ω - k 0) 0 ∂μ = b := hE 0
  constructor
  · have h1 : ∫ ω, (M.F (Fin.succ 0) ω - k 0) ∂μ ≤ ∫ ω, max (M.F (Fin.succ 0) ω - k 0) 0 ∂μ :=
      integral_mono (hF.sub (integrable_const _)) hC fun ω => le_max_left _ _
    rw [integral_sub hF (integrable_const _), hmean, hE0, integral_const, probReal_univ,
      one_smul] at h1
    exact h1
  · have h0 : 0 ≤ᵐ[μ] fun ω => M.F (Fin.succ 0) ω - max (M.F (Fin.succ 0) ω - k 0) 0 := by
      filter_upwards [M.nonneg (Fin.succ 0)] with ω hω
      exact sub_nonneg.2 (max_le (by linarith) hω)
    have h1 : ∫ ω, (M.F (Fin.succ 0) ω - max (M.F (Fin.succ 0) ω - k 0) 0) ∂μ = F₀ - b := by
      rw [integral_sub hF hC, hmean, hE0]
    have h2 : 0 ≤ F₀ - b := h1 ▸ integral_nonneg_of_ae h0
    refine lt_of_le_of_ne (by linarith) fun h3 => ?_
    rw [h3, sub_self, integral_eq_zero_iff_of_nonneg_ae h0 (hF.sub hC)] at h1
    have h4 : ∫ ω, max (M.F (Fin.succ 0) ω - k 0) 0 ∂μ = 0 := by
      rw [integral_congr_ae (g := fun _ => (0 : ℝ)), integral_zero]
      filter_upwards [h1, M.nonneg (Fin.succ 0)] with ω h5 h6
      have h5 : M.F (Fin.succ 0) ω - max (M.F (Fin.succ 0) ω - k 0) 0 = 0 := h5
      rcases max_choice (M.F (Fin.succ 0) ω - k 0) 0 with h7 | h7
      · rw [h7] at h5
        linarith
      · exact h7
    exact hb.ne' (hE0.symm.trans h4)

end Market

/-- The minimum of `α s + ∑ w` under the condition (H) is attained, with `s ≤ 1`. In the written proof
this is `min_{0 ≤ s ≤ 1} [α s + τ(s)]`, with the minimum `τ(s)` over the weights inside. -/
theorem exists_cheapest_hedge {n : ℕ} {k : Fin (n + 1) → ℝ} (hk : ∀ i, 0 < k i) {α : ℝ}
    (hα : 0 < α) : ∃ (s : ℝ) (w : Fin n → ℝ), IsHedge k s w ∧ s ≤ 1 ∧
      ∀ (s' : ℝ) (w' : Fin n → ℝ), IsHedge k s' w' → α * s + ∑ l, w l ≤ α * s' + ∑ l, w' l := by
  let T : Set (ℝ × (Fin n → ℝ)) := Set.Icc 0 (1, fun _ => α) ∩ {p | ∀ i j : Fin (n + 1), i < j →
    k j - k i ≤ p.1 * k j +
      ∑ l : Fin n with i ≤ l.castSucc ∧ l.castSucc < j, (k j - k l.castSucc) * p.2 l}
  have hT : IsCompact T := by
    refine isCompact_Icc.inter_right ?_
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
    exact isClosed_le (by fun_prop) (by fun_prop)
  have hone : ((1, fun _ => 0) : ℝ × (Fin n → ℝ)) ∈ T := by
    refine ⟨⟨⟨zero_le_one, fun _ => le_rfl⟩, ⟨le_rfl, fun _ => hα.le⟩⟩, fun i j _ => ?_⟩
    have := hk i
    simp only [mul_zero, Finset.sum_const_zero]
    linarith
  obtain ⟨p, hp, hmin⟩ := hT.exists_isMinOn ⟨_, hone⟩
    (f := fun p : ℝ × (Fin n → ℝ) => α * p.1 + ∑ l, p.2 l) (by fun_prop)
  have hle : α * p.1 + ∑ l, p.2 l ≤ α := by
    have := isMinOn_iff.1 hmin _ hone
    simpa using this
  refine ⟨p.1, p.2, ⟨hp.1.1.1, fun l => hp.1.1.2 l, hp.2⟩, hp.1.2.1, fun s' w' h => ?_⟩
  have h0 : 0 ≤ ∑ l, w' l := Finset.sum_nonneg fun l _ => h.w_nonneg l
  have h1 : 0 ≤ α * s' := mul_nonneg hα.le h.s_nonneg
  by_cases h2 : s' ≤ 1
  · by_cases h3 : ∀ l, w' l ≤ α
    · exact isMinOn_iff.1 hmin (s', w') ⟨⟨⟨h.s_nonneg, h.w_nonneg⟩, ⟨h2, h3⟩⟩, h.cover⟩
    · push Not at h3
      obtain ⟨l, hl⟩ := h3
      have := Finset.single_le_sum (fun l _ => h.w_nonneg l) (Finset.mem_univ l)
      linarith
  · have := mul_le_mul_of_nonneg_left (not_le.1 h2).le hα.le
    linarith

/-- The cost of the superhedge `(s, w)` at equal quotes `b`. -/
theorem superhedge_cost {n : ℕ} {F₀ b : ℝ} (hb : 0 < b) (s : ℝ) (w : Fin n → ℝ) :
    s * F₀ + ∑ l, allCalls s w l * b = b * (1 + ((F₀ - b) / b * s + ∑ l, w l)) := by
  rw [sum_allCalls s w fun _ => b, ← Finset.sum_mul]
  field_simp
  ring

/-- "For equal quotes the cheapest superhedge has this form." Let the strikes be positive and
strictly increasing, and let `b` be a number with `0 < b < F₀` and `F₀ - k 0 ≤ b`; by `Market.equal_quotes_bounds` this holds whenever
all European prices of a market are equal to `b > 0`. Some `(s, w)` with the condition (H) and
`s ≤ 1` gives a superhedge that costs no more at the quotes `b` than any semi-static superhedge. -/
theorem exists_cheapest_superhedge {n : ℕ} {k : Fin (n + 1) → ℝ} (hk : StrictMono k)
    (hk0 : 0 < k 0) {F₀ b : ℝ} (hb : 0 < b) (hb0 : F₀ - k 0 ≤ b) (hbF : b < F₀) :
    ∃ (s : ℝ) (w : Fin n → ℝ), IsHedge k s w ∧ s ≤ 1 ∧ IsSuperhedge k 0 s (allCalls s w) ∧
      ∀ (c s' : ℝ) (w' : Fin (n + 1) → ℝ), IsSuperhedge k c s' w' →
        s * F₀ + ∑ l, allCalls s w l * b ≤ c + s' * F₀ + ∑ l, w' l * b := by
  have hpos : ∀ i, 0 < k i := fun i => hk0.trans_le (hk.monotone (Fin.zero_le i))
  obtain ⟨s, w, hw, hs1, hmin⟩ :=
    exists_cheapest_hedge hpos (div_pos (sub_pos.2 hbF) hb)
  refine ⟨s, w, hw, hs1, hw.isSuperhedge hk.monotone hk0 hs1, fun c s' w' h' => ?_⟩
  rw [superhedge_cost hb]
  set V := (F₀ - b) / b * s + ∑ l, w l
  have key : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, (1 - ε) * ((1 + V) * b) ≤ c + s' * F₀ + ∑ l, w' l * b := by
    intro ε hε
    obtain ⟨Ω, _, _, _, μ, M, hE, hA⟩ := exists_market_of_quotes.{0} hk hk0 hb hb0 hbF hmin hε
    have h1 := M.american_le_superhedge h'
    simp only [hE] at h1
    exact hA.trans h1
  have hlim : Filter.Tendsto (fun ε : ℝ => (1 - ε) * ((1 + V) * b)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 + V) * b)) := by
    have h : Continuous fun ε : ℝ => (1 - ε) * ((1 + V) * b) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [mul_comm]
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
  exact key ε hε

end AmericanCallSharpCeilingBlackQuotes
