/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallSharpCeilingBlackQuotes.Constant
public import AmericanCallSharpCeilingBlackQuotes.Prices
public import AmericanCallSharpCeilingBlackQuotes.Weights
public import Mathlib.Tactic.GCongr

/-!
# Hedges and the upper bound

In every market the American price is at most the cost of every hedge (Lemma 5 of the written
proof). The quantile function `T_σ` gives a hedge for every schedule (Lemma 6), which proves Theorem
3 and the bound (2.1) for each service time `σ`. `Worst.lean` derives Theorem 1(2) from (2.1).
Strikes may coincide here; the continuous-time bound uses this.
-/

@[expose] public section

open MeasureTheory

namespace AmericanCallSharpCeilingBlackQuotes

section

universe u

/-- A call is affine between two points with no strike strictly between them. -/
theorem call_affine {a b x k : ℝ} (hax : a ≤ x) (hxb : x ≤ b) (h : k ≤ a ∨ b ≤ k) :
    (b - a) * max (x - k) 0 = (b - x) * max (a - k) 0 + (x - a) * max (b - k) 0 := by
  rcases h with h | h
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    ring

/-- A call is affine beyond its strike. -/
theorem call_beyond {a x k : ℝ} (hax : a ≤ x) (h : k ≤ a) :
    max (x - k) 0 = max (a - k) 0 + (x - a) := by
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  ring

/-- The claim `φ_i(x) ≥ (x - K_i)^+` in the proof of Lemma 5. Equal strikes are allowed. -/
theorem IsHedge.covers {n : ℕ} {k : Fin (n + 1) → ℝ} (hk : Monotone k) (hk0 : 0 < k 0) {s : ℝ}
    {w : Fin n → ℝ} (h : IsHedge k s w) (hs1 : s ≤ 1) (i : Fin (n + 1)) {x : ℝ} (hx : 0 ≤ x) :
    max (x - k i) 0 ≤ s * x + ∑ l : Fin n with i ≤ l.castSucc, w l * max (x - k l.castSucc) 0 +
      (1 - s) * max (x - k (Fin.last n)) 0 := by
  have hs := h.s_nonneg
  have hki : ∀ j, 0 < k j := fun j => hk0.trans_le (hk (Fin.zero_le j))
  have hsum : ∀ y : ℝ, 0 ≤ ∑ l : Fin n with i ≤ l.castSucc, w l * max (y - k l.castSucc) 0 :=
    fun y => Finset.sum_nonneg fun l _ => mul_nonneg (h.w_nonneg l) (le_max_right _ _)
  have hlast : ∀ y : ℝ, 0 ≤ (1 - s) * max (y - k (Fin.last n)) 0 := fun y =>
    mul_nonneg (by linarith) (le_max_right _ _)
  let G : ℝ → ℝ := fun y => s * y + ∑ l : Fin n with i ≤ l.castSucc, w l * max (y - k l.castSucc) 0 +
      (1 - s) * max (y - k (Fin.last n)) 0 - (y - k i)
  have node : ∀ j, i ≤ j → 0 ≤ G (k j) := by
    intro j hij
    rcases hij.eq_or_lt with rfl | hij
    · have := hsum (k i)
      have := hlast (k i)
      have := mul_nonneg hs (hki i).le
      simp only [G]
      linarith
    · have h1 := h.cover i j hij
      have h2 : ∑ l : Fin n with i ≤ l.castSucc ∧ l.castSucc < j, (k j - k l.castSucc) * w l ≤
          ∑ l : Fin n with i ≤ l.castSucc, w l * max (k j - k l.castSucc) 0 := by
        refine (Finset.sum_le_sum fun l hl => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
          (s := Finset.univ.filter fun l : Fin n => i ≤ l.castSucc ∧ l.castSucc < j)
          (fun l hl => ?_) fun l _ _ => mul_nonneg (h.w_nonneg l) (le_max_right _ _))
        · rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (le_max_left _ _) (h.w_nonneg l)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
          exact hl.1
      have := hlast (k j)
      simp only [G]
      linarith
  have seg : ∀ j, i ≤ j → ∀ y, k i ≤ y → y ≤ k j → 0 ≤ G y := by
    intro j
    induction j using Fin.induction with
    | zero =>
      intro hij y h1 h2
      obtain rfl : i = 0 := le_antisymm hij (Fin.zero_le _)
      rw [le_antisymm h2 h1]
      exact node 0 le_rfl
    | succ j ih =>
      intro hij y h1 h2
      rcases hij.eq_or_lt with rfl | hij'
      · rw [le_antisymm h2 h1]
        exact node _ le_rfl
      · have hij'' : i ≤ j.castSucc := Fin.le_castSucc_iff.mpr hij'
        rcases le_total y (k j.castSucc) with h3 | h3
        · exact ih hij'' y h1 h3
        · rcases (hk (Fin.castSucc_lt_succ (i := j)).le).eq_or_lt with hab | hab
          · rw [le_antisymm (h2.trans hab.ge) h3]
            exact node _ hij''
          have e1 : ∀ l : Fin n, (k j.succ - k j.castSucc) * max (y - k l.castSucc) 0 =
              (k j.succ - y) * max (k j.castSucc - k l.castSucc) 0 +
                (y - k j.castSucc) * max (k j.succ - k l.castSucc) 0 := by
            intro l
            refine call_affine h3 h2 ?_
            rcases le_or_gt l.castSucc j.castSucc with hl | hl
            · exact Or.inl (hk hl)
            · exact Or.inr (hk (Fin.castSucc_lt_iff_succ_le.mp hl))
          have e2 := call_affine h3 h2 (k := k (Fin.last n)) (Or.inr (hk (Fin.le_last _)))
          have e3 : (k j.succ - k j.castSucc) *
              ∑ l : Fin n with i ≤ l.castSucc, w l * max (y - k l.castSucc) 0 =
              (k j.succ - y) *
                ∑ l : Fin n with i ≤ l.castSucc, w l * max (k j.castSucc - k l.castSucc) 0 +
              (y - k j.castSucc) *
                ∑ l : Fin n with i ≤ l.castSucc, w l * max (k j.succ - k l.castSucc) 0 := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun l _ => by linear_combination w l * e1 l
          have e4 : (k j.succ - k j.castSucc) * G y =
              (k j.succ - y) * G (k j.castSucc) + (y - k j.castSucc) * G (k j.succ) := by
            simp only [G]
            linear_combination e3 + (1 - s) * e2
          have h5 : 0 ≤ (k j.succ - k j.castSucc) * G y := by
            rw [e4]
            exact add_nonneg (mul_nonneg (by linarith) (node _ hij''))
              (mul_nonneg (by linarith) (node _ hij))
          exact nonneg_of_mul_nonneg_right h5 (sub_pos.mpr hab)
  have hG : k i ≤ x → 0 ≤ G x := by
    intro hix
    rcases le_total x (k (Fin.last n)) with h1 | h1
    · exact seg _ (Fin.le_last _) x hix h1
    · have h2 := node _ (Fin.le_last i)
      have e1 : ∑ l : Fin n with i ≤ l.castSucc, w l * max (x - k l.castSucc) 0 =
          ∑ l : Fin n with i ≤ l.castSucc, w l * max (k (Fin.last n) - k l.castSucc) 0 +
            tailSum w i * (x - k (Fin.last n)) := by
        rw [tailSum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [call_beyond h1 (hk (Fin.le_last _))]
        ring
      have e2 := call_beyond h1 (le_refl (k (Fin.last n)))
      have e3 : G x = G (k (Fin.last n)) + tailSum w i * (x - k (Fin.last n)) := by
        simp only [G]
        rw [e1, e2]
        ring
      rw [e3]
      exact add_nonneg h2 (mul_nonneg (tailSum_nonneg h.w_nonneg i) (by linarith))
  rcases le_total x (k i) with h1 | h1
  · rw [max_eq_right (by linarith)]
    exact add_nonneg (add_nonneg (mul_nonneg hs hx) (hsum x)) (hlast x)
  · rw [max_eq_left (by linarith)]
    have := hG h1
    simp only [G] at this
    linarith

/-- Linearity for the three parts of a hedge. -/
theorem integral_add_three {Ω : Type u} [MeasurableSpace Ω] {ν : Measure Ω} {f g h : Ω → ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν) (hh : Integrable h ν) :
    ∫ ω, (f ω + g ω + h ω) ∂ν = ∫ ω, f ω ∂ν + ∫ ω, g ω ∂ν + ∫ ω, h ω ∂ν := by
  have e1 : ∫ ω, (f ω + g ω + h ω) ∂ν = ∫ ω, (f ω + g ω) ∂ν + ∫ ω, h ω ∂ν :=
    integral_add (hf.add hg) hh
  rw [e1, integral_add hf hg]

namespace Market

variable {Ω : Type u} [m : MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {F₀ : ℝ}

/-- Conditional Jensen in the integrated form that the hedge argument uses. -/
theorem setIntegral_call_le (M : Market.{u} μ n F₀) {i j : Fin (n + 2)} (hij : i ≤ j)
    {A : Set Ω} (hA : MeasurableSet[M.ℱ i] A) (c : ℝ) :
    ∫ ω in A, max (M.F i ω - c) 0 ∂μ ≤ ∫ ω in A, max (M.F j ω - c) 0 ∂μ := by
  have := M.prob
  have hB : MeasurableSet[M.ℱ i] {ω | c < M.F i ω} :=
    (M.martingale.1 i).measurable measurableSet_Ioi
  have hB' : MeasurableSet {ω | c < M.F i ω} := M.ℱ.le i _ hB
  have hi : ∀ l, Integrable (fun ω => M.F l ω - c) μ := fun l =>
    (M.martingale.integrable l).sub (integrable_const c)
  have e1 : ∀ ω, max (M.F i ω - c) 0 = {ω | c < M.F i ω}.indicator (fun ω => M.F i ω - c) ω := by
    intro ω
    by_cases hω : c < M.F i ω
    · rw [Set.indicator_of_mem (by exact hω), max_eq_left (by linarith)]
    · rw [Set.indicator_of_notMem (by exact hω), max_eq_right (by linarith)]
  have e2 : ∫ ω in A ∩ {ω | c < M.F i ω}, M.F i ω ∂μ = ∫ ω in A ∩ {ω | c < M.F i ω}, M.F j ω ∂μ :=
    M.martingale.setIntegral_eq hij (@MeasurableSet.inter _ (M.ℱ i) _ _ hA hB)
  calc ∫ ω in A, max (M.F i ω - c) 0 ∂μ
      = ∫ ω in A ∩ {ω | c < M.F i ω}, (M.F i ω - c) ∂μ := by
        rw [← setIntegral_indicator hB']
        exact integral_congr_ae (.of_forall fun ω => e1 ω)
    _ = ∫ ω in A ∩ {ω | c < M.F i ω}, (M.F j ω - c) ∂μ := by
        rw [integral_sub (M.martingale.integrable _).integrableOn (integrable_const c).integrableOn,
          integral_sub (M.martingale.integrable _).integrableOn (integrable_const c).integrableOn, e2]
    _ ≤ ∫ ω in A ∩ {ω | c < M.F i ω}, max (M.F j ω - c) 0 ∂μ :=
        setIntegral_mono (hi j).integrableOn (M.integrable_call j c).integrableOn
          fun ω => le_max_left _ _
    _ ≤ ∫ ω in A, max (M.F j ω - c) 0 ∂μ :=
        setIntegral_mono_set (M.integrable_call j c).integrableOn
          (.of_forall fun ω => le_max_right _ _) (.of_forall Set.inter_subset_left)

theorem integral_eq (M : Market.{u} μ n F₀) (i : Fin (n + 2)) : ∫ ω, M.F i ω ∂μ = F₀ := by
  have := M.prob
  have h := M.martingale.setIntegral_eq (Fin.zero_le i) MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ] at h
  rw [← h, integral_congr_ae M.start]
  simp

/-- Lemma 5 for a single exercise rule. -/
theorem payoff_le_cost (M : Market.{u} μ n F₀) {k : Fin (n + 1) → ℝ} (hk : Monotone k)
    (hk0 : 0 < k 0) {s : ℝ} {w : Fin n → ℝ} (hw : IsHedge k s w) (hs1 : s ≤ 1)
    {τ : Ω → Fin (n + 1)} (hτ : M.IsExerciseRule τ) :
    M.payoff k τ ≤ s * F₀ + (1 - s) * M.european k (Fin.last n) +
      ∑ l, w l * M.european k l.castSucc := by
  have := M.prob
  have hτA : ∀ i, MeasurableSet[M.ℱ i.succ] {ω | τ ω = i} := by
    intro i
    have e : {ω | τ ω = i} = {ω | τ ω ≤ i} \ ⋃ j : Fin (n + 1), ⋃ _ : j < i, {ω | τ ω ≤ j} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion, not_exists, not_le]
      constructor
      · rintro rfl
        exact ⟨le_rfl, fun j hj => hj⟩
      · rintro ⟨h1, h2⟩
        by_contra hne
        exact lt_irrefl _ (h2 _ (lt_of_le_of_ne h1 hne))
    rw [e]
    refine @MeasurableSet.diff _ (M.ℱ i.succ) _ _ (hτ i) (@MeasurableSet.iUnion _ _ (M.ℱ i.succ) _ _
      fun j => @MeasurableSet.iUnion _ _ (M.ℱ i.succ) _ _ fun hj => ?_)
    exact M.ℱ.mono (Fin.succ_le_succ_iff.mpr hj.le) _ (hτ j)
  have hτA' : ∀ i, MeasurableSet {ω | τ ω = i} := fun i => M.ℱ.le _ _ (hτA i)
  let C : Fin (n + 1) → Fin (n + 1) → Ω → ℝ := fun i l ω => max (M.F i.succ ω - k l) 0
  have hC : ∀ i l, Integrable (C i l) μ := fun i l => M.integrable_call _ _
  have hC0 : ∀ i l ω, 0 ≤ C i l ω := fun i l ω => le_max_right _ _
  let X : Ω → ℝ := fun ω => s * M.F (Fin.last n).succ ω +
    ∑ l : Fin n, w l * C l.castSucc l.castSucc ω + (1 - s) * C (Fin.last n) (Fin.last n) ω
  have hF : ∀ i, Integrable (M.F i) μ := M.martingale.integrable
  have hsF : ∀ i, Integrable (fun ω => s * M.F i ω) μ := fun i => (hF i).const_mul s
  have hCc : ∀ (d : ℝ) i l, Integrable (fun ω => d * C i l ω) μ := fun d i l => (hC i l).const_mul d
  have hsumI : Integrable (fun ω => ∑ l : Fin n, w l * C l.castSucc l.castSucc ω) μ :=
    integrable_finsetSum _ fun l _ => (hC _ _).const_mul _
  have hX : Integrable X μ :=
    (((hF _).const_mul s).add hsumI).add ((hC _ _).const_mul _)
  have hXint : ∫ ω, X ω ∂μ = s * F₀ + (1 - s) * M.european k (Fin.last n) +
      ∑ l, w l * M.european k l.castSucc := by
    simp only [X]
    rw [integral_add_three (hsF _) hsumI (hCc _ _ _), integral_finsetSum _ fun l _ => hCc _ _ _]
    simp only [integral_const_mul, M.integral_eq, european, C]
    ring
  let P : Ω → ℝ := fun ω => C (τ ω) (τ ω) ω
  have hind : ∀ (f : Fin (n + 1) → Ω → ℝ) ω, f (τ ω) ω = ∑ i, {ω | τ ω = i}.indicator (f i) ω := by
    intro f ω
    rw [Finset.sum_eq_single (τ ω)]
    · rw [Set.indicator_of_mem (by simp)]
    · intro j _ hj
      exact Set.indicator_of_notMem (by simpa using hj.symm) _
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hP : Integrable P μ := by
    have e : P = fun ω => ∑ i, {ω | τ ω = i}.indicator (C i i) ω := funext (hind fun i => C i i)
    rw [e]
    exact integrable_finsetSum _ fun i _ => (hC i i).indicator (hτA' i)
  have split : ∀ f : Ω → ℝ, Integrable f μ → ∫ ω, f ω ∂μ = ∑ i, ∫ ω in {ω | τ ω = i}, f ω ∂μ := by
    intro f hf
    calc ∫ ω, f ω ∂μ = ∫ ω, ∑ i, {ω | τ ω = i}.indicator f ω ∂μ :=
          integral_congr_ae (.of_forall (hind fun _ => f))
      _ = ∑ i, ∫ ω, {ω | τ ω = i}.indicator f ω ∂μ :=
          integral_finsetSum _ fun i _ => hf.indicator (hτA' i)
      _ = _ := Finset.sum_congr rfl fun i _ => integral_indicator (hτA' i)
  have main : ∀ i, ∫ ω in {ω | τ ω = i}, P ω ∂μ ≤ ∫ ω in {ω | τ ω = i}, X ω ∂μ := by
    intro i
    let Y : Ω → ℝ := fun ω => s * M.F i.succ ω +
      ∑ l : Fin n with i ≤ l.castSucc, w l * C i l.castSucc ω + (1 - s) * C i (Fin.last n) ω
    let Y' : Ω → ℝ := fun ω => s * M.F (Fin.last n).succ ω +
      ∑ l : Fin n with i ≤ l.castSucc, w l * C l.castSucc l.castSucc ω +
        (1 - s) * C (Fin.last n) (Fin.last n) ω
    have hYs : Integrable (fun ω => ∑ l : Fin n with i ≤ l.castSucc, w l * C i l.castSucc ω) μ :=
      integrable_finsetSum _ fun l _ => (hC _ _).const_mul _
    have hYs' : Integrable
        (fun ω => ∑ l : Fin n with i ≤ l.castSucc, w l * C l.castSucc l.castSucc ω) μ :=
      integrable_finsetSum _ fun l _ => (hC _ _).const_mul _
    have hY : Integrable Y μ := (((hF _).const_mul s).add hYs).add ((hC _ _).const_mul _)
    have hY' : Integrable Y' μ := (((hF _).const_mul s).add hYs').add ((hC _ _).const_mul _)
    have h1 : ∫ ω in {ω | τ ω = i}, P ω ∂μ ≤ ∫ ω in {ω | τ ω = i}, Y ω ∂μ := by
      refine setIntegral_mono_on_ae hP.integrableOn hY.integrableOn (hτA' _) ?_
      filter_upwards [M.nonneg i.succ] with ω h0 hω
      have hω : τ ω = i := hω
      simp only [P, hω]
      exact hw.covers hk hk0 hs1 i h0
    have h2 : ∫ ω in {ω | τ ω = i}, Y ω ∂μ ≤ ∫ ω in {ω | τ ω = i}, Y' ω ∂μ := by
      simp only [Y, Y']
      rw [integral_add_three (hsF _).integrableOn hYs.integrableOn (hCc _ _ _).integrableOn,
        integral_add_three (hsF _).integrableOn hYs'.integrableOn (hCc _ _ _).integrableOn,
        integral_finsetSum _ fun l _ => (hCc _ _ _).integrableOn,
        integral_finsetSum _ fun l _ => (hCc _ _ _).integrableOn]
      simp only [integral_const_mul]
      have e1 : ∫ ω in {ω | τ ω = i}, M.F i.succ ω ∂μ =
          ∫ ω in {ω | τ ω = i}, M.F (Fin.last n).succ ω ∂μ :=
        M.martingale.setIntegral_eq (Fin.succ_le_succ_iff.mpr (Fin.le_last _)) (hτA i)
      rw [e1]
      refine add_le_add (add_le_add le_rfl (Finset.sum_le_sum fun l hl => ?_)) ?_
      · exact mul_le_mul_of_nonneg_left (M.setIntegral_call_le
          (Fin.succ_le_succ_iff.mpr (Finset.mem_filter.mp hl).2) (hτA i) _) (hw.w_nonneg l)
      · exact mul_le_mul_of_nonneg_left (M.setIntegral_call_le
          (Fin.succ_le_succ_iff.mpr (Fin.le_last _)) (hτA i) _) (by linarith)
    have h3 : ∫ ω in {ω | τ ω = i}, Y' ω ∂μ ≤ ∫ ω in {ω | τ ω = i}, X ω ∂μ := by
      refine setIntegral_mono hY'.integrableOn hX.integrableOn ?_
      intro ω
      have h4 : ∑ l : Fin n with i ≤ l.castSucc, w l * C l.castSucc l.castSucc ω ≤
          ∑ l : Fin n, w l * C l.castSucc l.castSucc ω :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun l _ _ => mul_nonneg (hw.w_nonneg l) (hC0 _ _ _)
      simp only [Y', X]
      linarith
    exact h1.trans (h2.trans h3)
  calc M.payoff k τ = ∑ i, ∫ ω in {ω | τ ω = i}, P ω ∂μ := split P hP
    _ ≤ ∑ i, ∫ ω in {ω | τ ω = i}, X ω ∂μ := Finset.sum_le_sum fun i _ => main i
    _ = ∫ ω, X ω ∂μ := (split _ hX).symm
    _ = _ := hXint

/-- **Lemma 5** of the written proof. -/
theorem american_le_cost (M : Market.{u} μ n F₀) {k : Fin (n + 1) → ℝ} (hk : Monotone k)
    (hk0 : 0 < k 0) {s : ℝ} {w : Fin n → ℝ} (hw : IsHedge k s w) (hs1 : s ≤ 1) :
    M.american k ≤ s * F₀ + (1 - s) * M.european k (Fin.last n) +
      ∑ l, w l * M.european k l.castSucc := by
  refine (M.isLUB_american k).2 ?_
  rintro _ ⟨τ, hτ, rfl⟩
  exact M.payoff_le_cost hk hk0 hw hs1 hτ

/-- Jensen's inequality for the first exercise date, as used in the proof of Theorem 1(2). -/
theorem sub_le_european (M : Market.{u} μ n F₀) (k : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    F₀ - k i ≤ M.european k i := by
  have := M.prob
  have e : ∫ ω, (M.F i.succ ω - k i) ∂μ = F₀ - k i := by
    rw [integral_sub (M.martingale.integrable i.succ) (integrable_const (k i)), M.integral_eq]
    simp
  rw [← e]
  exact integral_mono ((M.martingale.integrable i.succ).sub (integrable_const (k i)))
    (M.integrable_call i.succ (k i)) fun ω => le_max_left (M.F i.succ ω - k i) 0

end Market

/-! ## The universal hedge -/

/-- The weights of the universal hedge of Lemma 6, `T_σ(K_l / K) - T_σ(K_{l+1} / K)`, for strikes
`k` with last entry `K`. For the strikes of a schedule they are `hedgeWeight`. -/
noncomputable def quantileWeight {n : ℕ} (k : Fin (n + 1) → ℝ) (σ : ℝ) (l : Fin n) : ℝ :=
  waitQuantile σ (k l.castSucc / k (Fin.last n)) - waitQuantile σ (k l.succ / k (Fin.last n))

section Universal

variable {n : ℕ} {k : Fin (n + 1) → ℝ}

theorem normalized_mem (hk : Monotone k) (hk0 : 0 < k 0) (i : Fin (n + 1)) :
    k i / k (Fin.last n) ∈ Set.Ioc (0 : ℝ) 1 := by
  have h1 : ∀ j, 0 < k j := fun j => hk0.trans_le (hk (Fin.zero_le j))
  exact ⟨div_pos (h1 i) (h1 _), (div_le_one (h1 _)).2 (hk (Fin.le_last i))⟩

theorem quantileWeight_nonneg (hk : Monotone k) (hk0 : 0 < k 0) {σ : ℝ}
    (hσ : σ ∈ Set.Ico (0 : ℝ) 1) (l : Fin n) : 0 ≤ quantileWeight k σ l := by
  have h1 : 0 < k (Fin.last n) := hk0.trans_le (hk (Fin.zero_le _))
  exact sub_nonneg.2 (waitQuantile_antitoneOn hσ (normalized_mem hk hk0 _) (normalized_mem hk hk0 _)
    (div_le_div_of_nonneg_right (hk (Fin.castSucc_lt_succ (i := l)).le) h1.le))

theorem sum_quantileWeight (hk : Monotone k) (hk0 : 0 < k 0) {σ : ℝ}
    (hσ : σ ∈ Set.Ico (0 : ℝ) 1) :
    ∑ l, quantileWeight k σ l = waitQuantile σ (k 0 / k (Fin.last n)) := by
  have h1 : 0 < k (Fin.last n) := hk0.trans_le (hk (Fin.zero_le _))
  have h2 := tailSum_sub (fun i => -waitQuantile σ (k i / k (Fin.last n))) 0
  rw [tailSum_zero, div_self h1.ne', waitQuantile_eq_zero hσ hσ.2.le] at h2
  calc ∑ l, quantileWeight k σ l = _ := Finset.sum_congr rfl fun l _ => by
        rw [quantileWeight]
        exact (neg_sub_neg _ _).symm
    _ = _ := h2.trans (by ring)

theorem intervalIntegrable_quantile (hk : Monotone k) (hk0 : 0 < k 0) {σ : ℝ}
    (hσ : σ ∈ Set.Ico (0 : ℝ) 1) (a b : Fin (n + 1)) :
    IntervalIntegrable (waitQuantile σ) MeasureTheory.volume (k a / k (Fin.last n))
      (k b / k (Fin.last n)) := by
  have hmem := normalized_mem hk hk0
  refine ((waitQuantile_antitoneOn hσ).mono fun x hx => ?_).intervalIntegrable
  exact ⟨(lt_min (hmem a).1 (hmem b).1).trans_le hx.1, hx.2.trans (max_le (hmem a).2 (hmem b).2)⟩

/-- The comparison of the sum in (H') with the integral in (1.1), by induction over the later
strike, together with the telescoping sum of the weights. -/
theorem integral_le_sum_quantileWeight (hk : Monotone k) (hk0 : 0 < k 0) {σ : ℝ}
    (hσ : σ ∈ Set.Ico (0 : ℝ) 1) (i : Fin (n + 1)) : ∀ j, i ≤ j →
    ∫ m in (k i / k (Fin.last n))..(k j / k (Fin.last n)),
        (waitQuantile σ (k i / k (Fin.last n)) - waitQuantile σ m) ≤
      ∑ l : Fin n with i ≤ l.castSucc ∧ l.castSucc < j,
        (k j / k (Fin.last n) - k l.castSucc / k (Fin.last n)) * quantileWeight k σ l ∧
    ∑ l : Fin n with i ≤ l.castSucc ∧ l.castSucc < j, quantileWeight k σ l =
      waitQuantile σ (k i / k (Fin.last n)) - waitQuantile σ (k j / k (Fin.last n)) := by
  have hK : 0 < k (Fin.last n) := hk0.trans_le (hk (Fin.zero_le _))
  have hmem := normalized_mem hk hk0
  set c : Fin (n + 1) → ℝ := fun i => k i / k (Fin.last n) with hc
  have hcm : Monotone c := fun a b hab => div_le_div_of_nonneg_right (hk hab) hK.le
  have hT := waitQuantile_antitoneOn hσ
  have hint : ∀ a b, IntervalIntegrable (waitQuantile σ) MeasureTheory.volume (c a) (c b) :=
    intervalIntegrable_quantile hk hk0 hσ
  intro j
  induction j using Fin.induction with
  | zero =>
    intro hj
    obtain rfl : i = 0 := le_antisymm hj (Fin.zero_le _)
    rw [Finset.filter_false_of_mem fun l _ h => absurd h.2 (not_lt.2 (Fin.zero_le _))]
    simp
  | succ j ih =>
    intro hj
    rcases hj.eq_or_lt with rfl | hj'
    · rw [Finset.filter_false_of_mem fun l _ h => absurd h.2 (not_lt.2 h.1)]
      simp
    · have hj2 : i ≤ j.castSucc := Fin.le_castSucc_iff.2 hj'
      obtain ⟨ih1, ih2⟩ := ih hj2
      have hset : (Finset.univ.filter fun l : Fin n => i ≤ l.castSucc ∧ l.castSucc < j.succ) =
          insert j (Finset.univ.filter fun l : Fin n => i ≤ l.castSucc ∧ l.castSucc < j.castSucc) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
          Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.ext_iff] at hj2 ⊢
        omega
      have hnot : j ∉ Finset.univ.filter
          fun l : Fin n => i ≤ l.castSucc ∧ l.castSucc < j.castSucc := by
        simp
      have hsum : ∑ l : Fin n with i ≤ l.castSucc ∧ l.castSucc < j.succ, quantileWeight k σ l =
          waitQuantile σ (c i) - waitQuantile σ (c j.succ) := by
        rw [hset, Finset.sum_insert hnot, ih2, quantileWeight]
        ring
      refine ⟨?_, hsum⟩
      have hcj : c j.castSucc ≤ c j.succ := hcm (Fin.castSucc_lt_succ (i := j)).le
      have h1 : ∑ l : Fin n with i ≤ l.castSucc ∧ l.castSucc < j.succ,
          (c j.succ - c l.castSucc) * quantileWeight k σ l =
          ∑ l : Fin n with i ≤ l.castSucc ∧ l.castSucc < j.castSucc,
            (c j.castSucc - c l.castSucc) * quantileWeight k σ l +
          (c j.succ - c j.castSucc) * (waitQuantile σ (c i) - waitQuantile σ (c j.succ)) := by
        have e : ∑ l : Fin n with i ≤ l.castSucc ∧ l.castSucc < j.castSucc,
            (c j.succ - c l.castSucc) * quantileWeight k σ l =
            ∑ l : Fin n with i ≤ l.castSucc ∧ l.castSucc < j.castSucc,
              (c j.castSucc - c l.castSucc) * quantileWeight k σ l +
            (c j.succ - c j.castSucc) *
              ∑ l : Fin n with i ≤ l.castSucc ∧ l.castSucc < j.castSucc, quantileWeight k σ l := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun l _ => by ring
        rw [← hsum, hset, Finset.sum_insert hnot, Finset.sum_insert hnot, e]
        ring
      have h2 : ∫ m in (c j.castSucc)..(c j.succ), (waitQuantile σ (c i) - waitQuantile σ m) ≤
          (c j.succ - c j.castSucc) * (waitQuantile σ (c i) - waitQuantile σ (c j.succ)) := by
        have h3 := intervalIntegral.integral_mono_on hcj
          (intervalIntegrable_const.sub (hint j.castSucc j.succ))
          (intervalIntegrable_const (c := waitQuantile σ (c i) - waitQuantile σ (c j.succ)))
          fun x hx => sub_le_sub_left (hT ⟨(hmem j.castSucc).1.trans_le hx.1,
            hx.2.trans (hmem j.succ).2⟩ (hmem j.succ) hx.2) _
        exact h3.trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul])
      rw [h1, ← intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_const.sub (hint i j.castSucc))
        (intervalIntegrable_const.sub (hint j.castSucc j.succ))]
      exact add_le_add ih1 h2

/-- **Lemma 6** of the written proof. It combines (1.1) with the previous comparison. -/
theorem isHedge_quantileWeight (hk : Monotone k) (hk0 : 0 < k 0) {σ : ℝ}
    (hσ : σ ∈ Set.Ico (0 : ℝ) 1) : IsHedge k (1 - σ) (quantileWeight k σ) := by
  have hK : 0 < k (Fin.last n) := hk0.trans_le (hk (Fin.zero_le _))
  have hmem := normalized_mem hk hk0
  refine ⟨by linarith [hσ.2], quantileWeight_nonneg hk hk0 hσ, fun i j hij => ?_⟩
  set c : Fin (n + 1) → ℝ := fun i => k i / k (Fin.last n) with hc
  have hcm : Monotone c := fun a b hab => div_le_div_of_nonneg_right (hk hab) hK.le
  have h1 := (area_ge hσ (hmem i).1 (hcm hij.le) (hmem j).2).trans (integral_le_sum_quantileWeight hk hk0 hσ i j hij.le).1
  have h2 := mul_le_mul_of_nonneg_left h1 hK.le
  have h3 : ∀ a, k (Fin.last n) * c a = k a := fun a => mul_div_cancel₀ _ hK.ne'
  rw [Finset.mul_sum] at h2
  have h4 : ∑ l : Fin n with i ≤ l.castSucc ∧ l.castSucc < j,
      k (Fin.last n) * ((c j - c l.castSucc) * quantileWeight k σ l) =
      ∑ l : Fin n with i ≤ l.castSucc ∧ l.castSucc < j,
        (k j - k l.castSucc) * quantileWeight k σ l :=
    Finset.sum_congr rfl fun l _ => by
      rw [← h3 j, ← h3 l.castSucc]
      ring
  rw [h4] at h2
  have h5 : k (Fin.last n) * (σ * c j - c i) = σ * k j - k i := by
    rw [← h3 j, ← h3 i]
    ring
  linarith

/-- The computation (2.1) of the written proof, for a hedge with arbitrary weights. -/
theorem Market.american_le_of_hedge {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {F₀ : ℝ}
    (M : Market.{u} μ n F₀) (hk : Monotone k) (hk0 : 0 < k 0) (hF : k 0 < F₀) {s : ℝ}
    {w : Fin n → ℝ} (hw : IsHedge k s w) (hs1 : s ≤ 1) {b : ℝ} (hb : ∀ i, M.european k i ≤ b) :
    M.american k ≤ (1 + (k 0 / (F₀ - k 0) * s + ∑ l, w l)) * b := by
  have h1 := M.american_le_cost hk hk0 hw hs1
  have hB : 0 < F₀ - k 0 := by linarith
  have h2 : F₀ - k 0 ≤ b := (M.sub_le_european k 0).trans (hb 0)
  have h3 : ∑ l, w l * M.european k l.castSucc ≤ (∑ l, w l) * b := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hb _) (hw.w_nonneg l)
  have h4 : (1 - s) * M.european k (Fin.last n) ≤ (1 - s) * b :=
    mul_le_mul_of_nonneg_left (hb _) (by linarith)
  have h5 : k 0 ≤ k 0 / (F₀ - k 0) * b := by
    calc k 0 = k 0 / (F₀ - k 0) * (F₀ - k 0) := (div_mul_cancel₀ _ hB.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (div_pos hk0 hB).le
  have h6 : s * F₀ ≤ s * (b + k 0 / (F₀ - k 0) * b) :=
    mul_le_mul_of_nonneg_left (by linarith) hw.s_nonneg
  linarith

/-- The bound (2.1) of the written proof, for strikes that may coincide. -/
theorem Market.american_le_bracket {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {F₀ : ℝ}
    (M : Market.{u} μ n F₀) (hk : Monotone k) (hk0 : 0 < k 0) (hF : k 0 < F₀) {σ : ℝ}
    (hσ : σ ∈ Set.Ico (0 : ℝ) 1) {b : ℝ} (hb : ∀ i, M.european k i ≤ b) :
    M.american k ≤ (1 + bracket (k 0 / (F₀ - k 0)) (k 0 / k (Fin.last n)) σ) * b := by
  have h := M.american_le_of_hedge hk hk0 hF (isHedge_quantileWeight hk hk0 hσ)
    (by linarith [hσ.1]) hb
  rwa [sum_quantileWeight hk hk0 hσ] at h

end Universal

end

set_option linter.unusedVariables false in
/-- **Theorem 3.** For every `S > Δ`, every schedule with total `Δ`, every market and every
`0 < σ < 1`, the American price is at most the cost `(1 - σ) F₀ + σ E_{n+1} + ∑ w_i E_i` of a hedge
with the stock and European calls, where `F₀ = S - Δ` and `w_i = hedgeWeight K D σ i`. All
coefficients are nonnegative. -/
theorem american_le_hedge.{u} (K S Δ : ℝ) (hΔ : 0 < Δ) (hΔK : Δ < K) (hΔS : Δ < S)
    (n : ℕ) (D : Fin n → ℝ) (hD : IsSchedule Δ D) (σ : ℝ) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (M : Market.{u} μ n (S - Δ)),
      M.american (strike K D) ≤
      (1 - σ) * (S - Δ) + σ * M.european (strike K D) (Fin.last n) +
        ∑ i : Fin n, hedgeWeight K D σ i * M.european (strike K D) i.castSucc) ∧
    0 ≤ 1 - σ ∧ 0 ≤ σ ∧ ∀ i, 0 ≤ hedgeWeight K D σ i := by
  have hσ' : σ ∈ Set.Ico (0 : ℝ) 1 := ⟨hσ.1.le, hσ.2⟩
  have hk := (strike_strictMono (K := K) hD).monotone
  have hk0 : 0 < strike K D 0 := by
    rw [strike_zero hD]
    linarith
  have hw : quantileWeight (strike K D) σ = hedgeWeight K D σ := by
    funext i
    rw [quantileWeight, hedgeWeight, strike_last]
  refine ⟨fun Ω _ μ M => ?_, by linarith [hσ.2], hσ.1.le, fun i => ?_⟩
  · have h := M.american_le_cost hk hk0 (isHedge_quantileWeight hk hk0 hσ') (by linarith [hσ.1])
    rwa [hw, sub_sub_cancel] at h
  · rw [← hw]
    exact quantileWeight_nonneg hk hk0 hσ' i

end AmericanCallSharpCeilingBlackQuotes
