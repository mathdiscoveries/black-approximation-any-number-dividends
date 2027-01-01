/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallSharpCeilingBlackQuotes.Prices
public import AmericanCallSharpCeilingBlackQuotes.Weights
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# Ladder markets

The markets of Section 3 of the written proof: a type is revealed at the first exercise date, and
then the price climbs a ladder that belongs to the type or falls to `0`. The probability space is
finite. A path is described by its type and the last date at which it is alive; one further point
stands for the paths that are never alive.
-/

@[expose] public section

open MeasureTheory

namespace AmericanCallSharpCeilingBlackQuotes

namespace Ladder

section

variable {n : ℕ}

/-- The probability, up to the factor `F₀ q`, that a path with ladder `z` is alive for the last time
at date `d`: the difference `z d - z (d+1)`, and `z d` itself at the last date. -/
noncomputable def drop (z : Fin (n + 1) → ℝ) (d : Fin (n + 1)) : ℝ :=
  Fin.lastCases (motive := fun _ => ℝ) (z (Fin.last n)) (fun l => z l.castSucc - z l.succ) d

theorem drop_nonneg {z : Fin (n + 1) → ℝ} (hz : Antitone z) (h0 : 0 ≤ z (Fin.last n))
    (d : Fin (n + 1)) : 0 ≤ drop z d := by
  induction d using Fin.lastCases with
  | last => simpa [drop] using h0
  | cast l => simpa [drop] using hz (Fin.castSucc_lt_succ (i := l)).le

/-- A path is alive at date `j` with probability `F₀ q z_j`. -/
theorem sum_drop (z : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    ∑ d, (if j ≤ d then drop z d else 0) = z j := by
  rw [Fin.sum_univ_castSucc, ite_eq_left (Fin.le_last j)]
  have h := tailSum_sub (fun i => -z i) j
  rw [tailSum, Finset.sum_filter] at h
  have h2 : ∑ l : Fin n, (if j ≤ l.castSucc then drop z l.castSucc else 0) =
      ∑ l : Fin n, if j ≤ l.castSucc then -z l.succ - -z l.castSucc else 0 := by
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · simp only [drop, Fin.lastCases_castSucc]
      ring
    · rfl
  rw [h2, h]
  simp only [drop, Fin.lastCases_last]
  ring

end

universe u

variable {ι : Type u} [Fintype ι] {n : ℕ}

/-- The path space of a ladder market with types `ι`: pairs of a type and the last date at which the
path is alive, and one further point for the paths that are never alive. -/
abbrev Space (ι : Type u) (n : ℕ) : Type u := Option (ι × Fin (n + 1))

/-- The probabilities of the paths: the path of type `t` that is alive for the last time at date `d`
has probability `F₀ q t (z t d - z t (d+1))`, where `z t` is `0` after the last date. The point
`none` has the remaining probability. -/
noncomputable def mass (F₀ : ℝ) (q : ι → ℝ) (z : ι → Fin (n + 1) → ℝ) : Space ι n → ℝ
  | none => 1 - F₀ * ∑ t, q t * z t 0
  | some (t, d) => F₀ * (q t * drop (z t) d)

/-- What is known at exercise date `j`: the type, and the last date alive if it is before `j`. -/
def observe (j : Fin (n + 1)) : Space ι n → Space ι n
  | none => none
  | some (t, d) => some (t, min d j)

/-- The process at exercise date `j`: it is `1 / z t j` while a path of type `t` is alive, and `0`
afterwards and on the point `none`. -/
noncomputable def value (z : ι → Fin (n + 1) → ℝ) (j : Fin (n + 1)) : Space ι n → ℝ
  | none => 0
  | some (t, d) => if j ≤ d then 1 / z t j else 0

omit [Fintype ι] in
theorem observe_observe {i j : Fin (n + 1)} (h : i ≤ j) (x : Space ι n) :
    observe i (observe j x) = observe i x := by
  rcases x with _ | ⟨t, d⟩
  · rfl
  · simp only [observe, min_assoc, min_eq_right h]

omit [Fintype ι] in
theorem value_observe (z : ι → Fin (n + 1) → ℝ) (j : Fin (n + 1)) (x : Space ι n) :
    value z j (observe j x) = value z j x := by
  rcases x with _ | ⟨t, d⟩
  · rfl
  · simp only [observe, value, le_min_iff, le_refl, and_true]

/-- The data of a ladder market with initial value `F₀ > 0`: weights `q t ≥ 0` of the types with sum
`1`, and for each type `t` a positive path `z t` that does not increase in the date, such that the
total probability `F₀ ∑ q t z t 0` of being alive at the first date is at most `1`. -/
structure Data (F₀ : ℝ) (q : ι → ℝ) (z : ι → Fin (n + 1) → ℝ) : Prop where
  F_pos : 0 < F₀
  q_nonneg : ∀ t, 0 ≤ q t
  q_sum : ∑ t, q t = 1
  anti : ∀ t, Antitone (z t)
  pos : ∀ t i, 0 < z t i
  start : F₀ * ∑ t, q t * z t 0 ≤ 1

theorem sum_space (f : Space ι n → ℝ) :
    ∑ x, f x = f none + ∑ t, ∑ d, f (some (t, d)) := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]

theorem mass_nonneg {F₀ : ℝ} {q : ι → ℝ} {z : ι → Fin (n + 1) → ℝ} (h : Data F₀ q z)
    (x : Space ι n) : 0 ≤ mass F₀ q z x := by
  rcases x with _ | ⟨t, d⟩
  · simp only [mass]
    linarith [h.start]
  · exact mul_nonneg h.F_pos.le (mul_nonneg (h.q_nonneg t) (drop_nonneg (h.anti t) (h.pos t _).le d))

/-- Sums of functions that depend on the type and on being alive at date `j`. -/
theorem sum_alive (F₀ : ℝ) (q : ι → ℝ) (z : ι → Fin (n + 1) → ℝ) (e : ι → Fin (n + 1)) (c : ι → ℝ) :
    ∑ t, ∑ d, mass F₀ q z (some (t, d)) * (if e t ≤ d then c t else 0) =
      F₀ * ∑ t, q t * (z t (e t) * c t) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  calc _ = ∑ d, F₀ * q t * c t * (if e t ≤ d then drop (z t) d else 0) :=
        Finset.sum_congr rfl fun d _ => by
          simp only [mass]
          split_ifs <;> ring
    _ = _ := by
        rw [← Finset.mul_sum, sum_drop]
        ring

theorem sum_mass {F₀ : ℝ} {q : ι → ℝ} {z : ι → Fin (n + 1) → ℝ} :
    ∑ x, mass F₀ q z x = 1 := by
  have h1 := sum_alive F₀ q z (fun _ => 0) (fun _ => 1)
  simp only [Fin.zero_le, ite_true, mul_one] at h1
  rw [sum_space, h1]
  simp only [mass]
  ring

/-- The law of the paths, as a probability mass function with the values `mass F₀ q z`. -/
noncomputable def law {F₀ : ℝ} {q : ι → ℝ} {z : ι → Fin (n + 1) → ℝ} (h : Data F₀ q z) :
    PMF (Space ι n) :=
  PMF.ofFintype (fun x => ENNReal.ofReal (mass F₀ q z x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => mass_nonneg h x, sum_mass, ENNReal.ofReal_one])

instance : MeasurableSpace (Space ι n) := ⊤

instance : DiscreteMeasurableSpace (Space ι n) := ⟨fun _ => trivial⟩

theorem integral_law {F₀ : ℝ} {q : ι → ℝ} {z : ι → Fin (n + 1) → ℝ} (h : Data F₀ q z)
    (f : Space ι n → ℝ) : ∫ x, f x ∂(law h).toMeasure = ∑ x, mass F₀ q z x * f x := by
  rw [PMF.integral_eq_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [law, PMF.ofFintype_apply, ENNReal.toReal_ofReal (mass_nonneg h x), smul_eq_mul]

theorem integrable_law {F₀ : ℝ} {q : ι → ℝ} {z : ι → Fin (n + 1) → ℝ} (h : Data F₀ q z)
    (f : Space ι n → ℝ) : Integrable f (law h).toMeasure :=
  Integrable.of_finite

/-- The information at each time: nothing at time `0`, and what `observe i` shows at exercise date
`i`, which is time `i + 1`. -/
@[instance_reducible] def info (j : Fin (n + 2)) : MeasurableSpace (Space ι n) :=
  Fin.cases (motive := fun _ => MeasurableSpace (Space ι n)) ⊥
    (fun i => MeasurableSpace.comap (observe i) ⊤) j

omit [Fintype ι] in
theorem info_mono : Monotone (info (ι := ι) (n := n)) := by
  intro i j hij
  induction i using Fin.cases with
  | zero => exact bot_le
  | succ i =>
    induction j using Fin.cases with
    | zero => exact absurd hij (not_le.2 (Fin.succ_pos i))
    | succ j =>
      rintro s ⟨t, -, rfl⟩
      refine ⟨observe i ⁻¹' t, trivial, ?_⟩
      ext x
      simp only [Set.mem_preimage, observe_observe (Fin.succ_le_succ_iff.1 hij)]

/-- The process at each time: the constant `F₀` at time `0`, and `value z i` at exercise date `i`,
which is time `i + 1`. -/
noncomputable def process (F₀ : ℝ) (z : ι → Fin (n + 1) → ℝ) (j : Fin (n + 2)) : Space ι n → ℝ :=
  Fin.cases (motive := fun _ => Space ι n → ℝ) (fun _ => F₀) (value z) j

/-- The martingale identity on an event that is known at date `i`. The right side does not depend on
the later date `j`. -/
theorem sum_event {F₀ : ℝ} {q : ι → ℝ} {z : ι → Fin (n + 1) → ℝ} (h : Data F₀ q z)
    {i j : Fin (n + 1)} (hij : i ≤ j) (g : Space ι n → ℝ) :
    ∑ x, mass F₀ q z x * (g (observe i x) * value z j x) = F₀ * ∑ t, q t * g (some (t, i)) := by
  have h1 := sum_alive F₀ q z (fun _ => j) fun t => g (some (t, i)) * (1 / z t j)
  rw [sum_space]
  simp only [value, mul_zero, zero_add]
  calc _ = ∑ t, ∑ d, mass F₀ q z (some (t, d)) *
        (if j ≤ d then g (some (t, i)) * (1 / z t j) else 0) := by
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun d _ => ?_
        split_ifs with hd
        · simp only [observe, min_eq_right (hij.trans hd)]
        · simp
    _ = _ := h1
    _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        have := (h.pos t j).ne'
        field_simp

/-- The market of the process `process F₀ z` with the information `info` under the law of the paths.
-/
noncomputable def market {F₀ : ℝ} {q : ι → ℝ} {z : ι → Fin (n + 1) → ℝ} (h : Data F₀ q z) :
    Market.{u} (law h).toMeasure n F₀ where
  prob := inferInstance
  ℱ := ⟨info, info_mono, fun _ => le_top⟩
  F := process F₀ z
  martingale := by
    have hmeas : ∀ i, StronglyMeasurable[info i] (process F₀ z i : Space ι n → ℝ) := by
      intro i
      induction i using Fin.cases with
      | zero => exact stronglyMeasurable_const
      | succ i =>
        have e : (process F₀ z i.succ : Space ι n → ℝ) = value z i ∘ observe i :=
          funext fun x => (value_observe z i x).symm
        rw [e]
        refine Measurable.stronglyMeasurable ?_
        exact (measurable_from_top (f := value z i)).comp (comap_measurable (observe i))
    refine ⟨hmeas, fun i j hij => ?_⟩
    refine (ae_eq_condExp_of_forall_setIntegral_eq le_top (integrable_law h _)
      (fun s _ _ => (integrable_law h _).integrableOn) (fun s hs _ => ?_)
      (hmeas i).aestronglyMeasurable).symm
    have hset : ∀ (s : Set (Space ι n)) (f : Space ι n → ℝ),
        ∫ x in s, f x ∂(law h).toMeasure =
          ∑ x, mass F₀ q z x * (s.indicator (fun _ => (1 : ℝ)) x * f x) := by
      intro s f
      rw [← integral_indicator (MeasurableSet.of_discrete), integral_law]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ s <;> simp [hx]
    have htot : ∀ j : Fin (n + 2), ∫ x, process F₀ z j x ∂(law h).toMeasure = F₀ := by
      intro j
      induction j using Fin.cases with
      | zero => simp [process]
      | succ j =>
        have := sum_event h (le_refl j) fun _ => 1
        simp only [one_mul, mul_one, h.q_sum] at this
        rw [integral_law]
        exact this
    induction i using Fin.cases with
    | zero =>
      rcases MeasurableSpace.measurableSet_bot_iff.1 hs with rfl | rfl
      · simp
      · rw [setIntegral_univ, setIntegral_univ, htot, htot]
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd hij (not_le.2 (Fin.succ_pos i))
      | succ j =>
        obtain ⟨t, -, rfl⟩ := hs
        have h1 := sum_event h (le_refl i) (t.indicator fun _ => (1 : ℝ))
        have h2 := sum_event h (Fin.succ_le_succ_iff.1 hij) (t.indicator fun _ => (1 : ℝ))
        rw [hset, hset]
        exact h1.trans h2.symm
  nonneg := fun i => ae_of_all _ fun x => by
    induction i using Fin.cases with
    | zero => exact h.F_pos.le
    | succ i =>
      rcases x with _ | ⟨t, d⟩
      · exact le_rfl
      · simp only [process, Fin.cases_succ, value]
        split_ifs
        · exact (one_div_pos.2 (h.pos t i)).le
        · exact le_rfl
  trivial_init := fun s hs => by
    rcases MeasurableSpace.measurableSet_bot_iff.1 hs with rfl | rfl <;> simp
  start := ae_of_all _ fun _ => rfl

/-- The value of exercising type `t` at date `e t`, for strikes that the ladders do not cross. -/
theorem market_payoff {F₀ : ℝ} {q : ι → ℝ} {z : ι → Fin (n + 1) → ℝ} (h : Data F₀ q z)
    {k : Fin (n + 1) → ℝ} (hk : ∀ i, 0 < k i) (hz : ∀ t i, k i * z t i ≤ 1) (e : ι → Fin (n + 1))
    (τ : Space ι n → Fin (n + 1)) (hτ : ∀ t d, τ (some (t, d)) = e t) :
    (market h).payoff k τ = F₀ * ∑ t, q t * (1 - k (e t) * z t (e t)) := by
  have h1 := sum_alive F₀ q z e fun t => 1 / z t (e t) - k (e t)
  rw [Market.payoff, integral_law, sum_space]
  have h2 : max ((market h).F (τ none).succ none - k (τ none)) 0 = 0 := by
    refine max_eq_right ?_
    have : (market h).F (τ none).succ none = 0 := rfl
    rw [this]
    linarith [hk (τ none)]
  rw [h2, mul_zero, zero_add]
  calc _ = ∑ t, ∑ d, mass F₀ q z (some (t, d)) *
        (if e t ≤ d then 1 / z t (e t) - k (e t) else 0) := by
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun d _ => ?_
        have h3 : (market h).F (τ (some (t, d))).succ (some (t, d)) =
            if e t ≤ d then 1 / z t (e t) else 0 := by
          rw [hτ]
          rfl
        rw [h3, hτ]
        split_ifs
        · rw [max_eq_left]
          rw [sub_nonneg, le_div_iff₀ (h.pos t _)]
          exact hz t _
        · rw [max_eq_right]
          linarith [hk (e t)]
    _ = _ := h1
    _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        have := (h.pos t (e t)).ne'
        field_simp

/-- The first formula of (3.1). -/
theorem market_european {F₀ : ℝ} {q : ι → ℝ} {z : ι → Fin (n + 1) → ℝ} (h : Data F₀ q z)
    {k : Fin (n + 1) → ℝ} (hk : ∀ i, 0 < k i) (hz : ∀ t i, k i * z t i ≤ 1) (i : Fin (n + 1)) :
    (market h).european k i = F₀ * ∑ t, q t * (1 - k i * z t i) :=
  market_payoff h hk hz (fun _ => i) (fun _ => i) fun _ _ => rfl

/-- The second formula of (3.1), as a lower bound with one exercise date `e t` for each type. -/
theorem le_market_american {F₀ : ℝ} {q : ι → ℝ} {z : ι → Fin (n + 1) → ℝ} (h : Data F₀ q z)
    {k : Fin (n + 1) → ℝ} (hk : ∀ i, 0 < k i) (hz : ∀ t i, k i * z t i ≤ 1) (e : ι → Fin (n + 1)) :
    F₀ * ∑ t, q t * (1 - k (e t) * z t (e t)) ≤ (market h).american k := by
  let τ : Space ι n → Fin (n + 1) := fun x => x.elim 0 fun y => e y.1
  rw [← market_payoff h hk hz e τ fun _ _ => rfl]
  refine ((market h).isLUB_american k).1 ⟨τ, fun i => ?_, rfl⟩
  refine ⟨{x | τ x ≤ i}, trivial, ?_⟩
  ext x
  rcases x with _ | ⟨t, d⟩ <;> rfl

end Ladder

universe u

/-- Ladder markets in every universe, on a finite sample space, with the European prices (3.1). The
American price is at least the value in (3.1) for each choice of one exercise date per type. -/
theorem exists_ladder_market {ι : Type} [Fintype ι] {n : ℕ} {F₀ : ℝ} {q : ι → ℝ}
    {z : ι → Fin (n + 1) → ℝ} (h : Ladder.Data F₀ q z) {k : Fin (n + 1) → ℝ} (hk : ∀ i, 0 < k i)
    (hz : ∀ t i, k i * z t i ≤ 1) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (_ : Finite Ω) (_ : MeasurableSingletonClass Ω)
      (μ : Measure Ω) (M : Market.{u} μ n F₀),
      (∀ i, M.european k i = F₀ * ∑ t, q t * (1 - k i * z t i)) ∧
      ∀ e : ι → Fin (n + 1), F₀ * ∑ t, q t * (1 - k (e t) * z t (e t)) ≤ M.american k := by
  have hsum : ∀ f : ι → ℝ, ∑ t : ULift.{u} ι, f t.down = ∑ t, f t := fun f =>
    Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl
  have h' : Ladder.Data F₀ (fun t : ULift.{u} ι => q t.down) (fun t => z t.down) :=
    ⟨h.F_pos, fun t => h.q_nonneg _, (hsum q).trans h.q_sum, fun t => h.anti _, fun t => h.pos _, by
      rw [hsum fun t => q t * z t 0]
      exact h.start⟩
  refine ⟨Ladder.Space (ULift.{u} ι) n, inferInstance, inferInstance, inferInstance, _,
    Ladder.market h', fun i => ?_, fun e => ?_⟩
  · rw [Ladder.market_european h' hk (fun t => hz _) i, hsum fun t => q t * (1 - k i * z t i)]
  · have := Ladder.le_market_american h' hk (fun t => hz _) fun t => e t.down
    rwa [hsum fun t => q t * (1 - k (e t) * z t (e t))] at this

end AmericanCallSharpCeilingBlackQuotes
