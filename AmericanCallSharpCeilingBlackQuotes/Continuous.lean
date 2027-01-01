/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallSharpCeilingBlackQuotes.Worst
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Dividends paid continuously

Theorem 4 of the written proof. A market in continuous time is compared with its restrictions to
uniform grids (upper bound), and a market with finitely many exercise dates is embedded in
continuous time (lower bound).
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace AmericanCallSharpCeilingBlackQuotes

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω}

/-! ## Finitely many dates: two more facts -/

theorem Market.integrable_payoff {n : ℕ} {F₀ : ℝ} (M : Market.{v} μ n F₀) (k : Fin (n + 1) → ℝ)
    {τ : Ω → Fin (n + 1)} (hτ : M.IsExerciseRule τ) :
    Integrable (fun ω => max (M.F (τ ω).succ ω - k (τ ω)) 0) μ := by
  have hle : ∀ i, MeasurableSet {ω | τ ω ≤ i} := fun i => M.ℱ.le _ _ (hτ i)
  have hm : ∀ i, MeasurableSet {ω | τ ω = i} := by
    intro i
    have e : {ω | τ ω = i} = {ω | τ ω ≤ i} \ ⋃ j : Fin (n + 1), ⋃ _ : j < i, {ω | τ ω ≤ j} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_iUnion, not_exists, not_le]
      exact ⟨fun h => ⟨h.le, fun j hj => h ▸ hj⟩, fun h => by
        by_contra hne
        exact lt_irrefl _ (h.2 _ (lt_of_le_of_ne h.1 hne))⟩
    rw [e]
    exact (hle i).diff (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hle j)
  have e : (fun ω => max (M.F (τ ω).succ ω - k (τ ω)) 0) =
      fun ω => ∑ i, {ω | τ ω = i}.indicator (fun ω => max (M.F i.succ ω - k i) 0) ω := by
    funext ω
    rw [Finset.sum_eq_single (τ ω)]
    · rw [Set.indicator_of_mem (by simp)]
    · intro j _ hj
      exact Set.indicator_of_notMem (by simpa using hj.symm) _
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [e]
  exact integrable_finsetSum _ fun i _ => (M.integrable_call _ _).indicator (hm i)

theorem isHedge_stock {n : ℕ} {k : Fin (n + 1) → ℝ} (hk0 : ∀ i, 0 ≤ k i) :
    IsHedge k 1 fun _ => 0 :=
  ⟨zero_le_one, fun _ => le_rfl, fun i j _ => by simp [hk0 i]⟩

namespace ContinuousMarket

variable {T F₀ : ℝ}

theorem integral_eq (M : ContinuousMarket.{v} μ T F₀) (hT : 0 ≤ T) (t : Set.Icc (0 : ℝ) T) :
    ∫ ω, M.F t ω ∂μ = F₀ := by
  have := M.prob
  have h := M.martingale.setIntegral_eq (show (⟨0, le_rfl, hT⟩ : Set.Icc (0 : ℝ) T) ≤ t from t.2.1)
    MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ] at h
  rw [← h, integral_congr_ae (M.start _ rfl)]
  simp

theorem integrable_call (M : ContinuousMarket.{v} μ T F₀) (t : Set.Icc (0 : ℝ) T) (c : ℝ) :
    Integrable (fun ω => max (M.F t ω - c) 0) μ := by
  have := M.prob
  exact ((M.martingale.integrable t).sub (integrable_const c)).pos_part

theorem european_le (M : ContinuousMarket.{v} μ T F₀) (hT : 0 ≤ T) {k : ℝ → ℝ}
    (t : Set.Icc (0 : ℝ) T) (hk : 0 ≤ k t) : M.european k t ≤ F₀ := by
  refine le_of_le_of_eq ?_ (M.integral_eq hT t)
  refine integral_mono_ae (M.integrable_call t (k t)) (M.martingale.integrable t) ?_
  filter_upwards [M.nonneg t] with ω hω
  exact max_le (by linarith) hω

/-! ## Restriction to a grid -/

/-- The market `M` seen at the times `g 0 ≤ g 1 ≤ …`, where `g 0` is time `0`. Exercise date `i` is
the time `g (i + 1)`. -/
def restrict (M : ContinuousMarket.{v} μ T F₀) {n : ℕ} (g : Fin (n + 2) → Set.Icc (0 : ℝ) T)
    (hg : Monotone g) (h0 : (g 0 : ℝ) = 0) : Market.{v} μ n F₀ where
  prob := M.prob
  ℱ := ⟨fun i => M.ℱ (g i), fun _ _ h => M.ℱ.mono (hg h), fun _ => M.ℱ.le _⟩
  F := fun i => M.F (g i)
  martingale := ⟨fun i => M.martingale.1 (g i), fun _ _ h => M.martingale.2 _ _ (hg h)⟩
  nonneg := fun i => M.nonneg (g i)
  trivial_init := M.trivial_init (g 0) h0
  start := M.start (g 0) h0

/-- The uniform grid `0, 0, h, 2h, …, T` with `h = T / (N + 1)`. Time `0` appears twice, as the
initial time and as the first exercise date. -/
noncomputable def grid (hT : 0 < T) (N : ℕ) (j : Fin (N + 1 + 2)) : Set.Icc (0 : ℝ) T :=
  ⟨((j : ℕ) - 1 : ℕ) * (T / (N + 1)), by positivity, by
    have h1 : (((j : ℕ) - 1 : ℕ) : ℝ) ≤ N + 1 := by
      have := j.2
      exact_mod_cast (by omega : (j : ℕ) - 1 ≤ N + 1)
    calc _ ≤ ((N : ℝ) + 1) * (T / (N + 1)) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = T := by field_simp⟩

theorem grid_monotone (hT : 0 < T) (N : ℕ) : Monotone (grid hT N) := by
  intro i j hij
  refine Subtype.mk_le_mk.2 (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact_mod_cast Nat.sub_le_sub_right hij 1

theorem grid_zero (hT : 0 < T) (N : ℕ) : (grid hT N 0 : ℝ) = 0 := by
  simp [grid]

theorem grid_succ (hT : 0 < T) (N : ℕ) (i : Fin (N + 1 + 1)) :
    (grid hT N i.succ : ℝ) = (i : ℕ) * (T / (N + 1)) := by
  simp [grid]

/-- The index of the first grid point at or after a time. -/
noncomputable def gridIndex (hT : 0 < T) (N : ℕ) (t : Set.Icc (0 : ℝ) T) : Fin (N + 1 + 1) :=
  ⟨⌈(t : ℝ) / (T / (N + 1))⌉₊, by
    have h : (0 : ℝ) < T / (N + 1) := by positivity
    refine Nat.lt_succ_of_le (Nat.ceil_le.2 ?_)
    rw [div_le_iff₀ h]
    push_cast
    calc (t : ℝ) ≤ T := t.2.2
      _ = _ := by field_simp⟩

theorem gridIndex_le_iff (hT : 0 < T) (N : ℕ) (t : Set.Icc (0 : ℝ) T) (i : Fin (N + 1 + 1)) :
    gridIndex hT N t ≤ i ↔ t ≤ grid hT N i.succ := by
  have h : (0 : ℝ) < T / (N + 1) := by positivity
  rw [Fin.le_def, ← Subtype.coe_le_coe, grid_succ, gridIndex, ← div_le_iff₀ h]
  exact Nat.ceil_le

theorem le_grid (hT : 0 < T) (N : ℕ) (t : Set.Icc (0 : ℝ) T) :
    t ≤ grid hT N (gridIndex hT N t).succ :=
  (gridIndex_le_iff hT N t _).1 le_rfl

theorem grid_le (hT : 0 < T) (N : ℕ) (t : Set.Icc (0 : ℝ) T) :
    (grid hT N (gridIndex hT N t).succ : ℝ) ≤ t + T / (N + 1) := by
  have h : (0 : ℝ) < T / (N + 1) := by positivity
  rw [grid_succ]
  have h1 := (Nat.ceil_lt_add_one (div_nonneg t.2.1 h.le)).le
  have h2 := mul_le_mul_of_nonneg_right h1 h.le
  rw [add_mul, div_mul_cancel₀ _ h.ne', one_mul] at h2
  exact h2

theorem tendsto_grid (hT : 0 < T) (t : Set.Icc (0 : ℝ) T) :
    Tendsto (fun N => grid hT N (gridIndex hT N t).succ) atTop (𝓝[≥] t) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun N => le_grid hT N t⟩
  rw [tendsto_subtype_rng]
  have h : Tendsto (fun N : ℕ => (t : ℝ) + T / (N + 1)) atTop (𝓝 t) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat T |>.comp (tendsto_add_atTop_nat 1) |>.congr
      fun m => by simp).const_add (t : ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun N => Subtype.coe_le_coe.2 (le_grid hT N t)) fun N => grid_le hT N t

/-- The passage to the limit in the upper bound of Theorem 4: a bound for all grids bounds every
exercise rule, by right-continuity and Fatou's lemma. -/
theorem payoff_le_of_grid (M : ContinuousMarket.{v} μ T F₀) (hT : 0 < T) {k : ℝ → ℝ}
    (hk : ContinuousOn k (Set.Icc 0 T)) {C : ℝ}
    (hC : ∀ N, (M.restrict (grid hT N) (grid_monotone hT N) (grid_zero hT N)).american
      (fun i => k (grid hT N i.succ)) ≤ C) {τ : Ω → Set.Icc (0 : ℝ) T} (hτ : M.IsExerciseRule τ) :
    M.payoff k τ ≤ C := by
  let R := fun N => M.restrict (grid hT N) (grid_monotone hT N) (grid_zero hT N)
  let σ : ∀ N, Ω → Fin (N + 1 + 1) := fun N ω => gridIndex hT N (τ ω)
  have hσ : ∀ N, (R N).IsExerciseRule (σ N) := by
    intro N i
    have e : {ω | σ N ω ≤ i} = {ω | τ ω ≤ grid hT N i.succ} := by
      ext ω
      exact gridIndex_le_iff hT N (τ ω) i
    rw [e]
    exact hτ _
  let f : ℕ → Ω → ℝ := fun N ω =>
    max (M.F (grid hT N (σ N ω).succ) ω - k (grid hT N (σ N ω).succ)) 0
  have hfi : ∀ N, Integrable (f N) μ := fun N =>
    (R N).integrable_payoff (fun i => k (grid hT N i.succ)) (hσ N)
  have hfC : ∀ N, ∫ ω, f N ω ∂μ ≤ C := fun N =>
    (((R N).isLUB_american _).1 ⟨σ N, hσ N, rfl⟩).trans (hC N)
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun N => f N ω) atTop
      (𝓝 (max (M.F (τ ω) ω - k (τ ω)) 0)) := by
    filter_upwards [M.right_continuous] with ω hω
    have h1 := (hω (τ ω)).tendsto.comp (tendsto_grid hT (τ ω))
    have h2 : Continuous fun t : Set.Icc (0 : ℝ) T => k t := continuousOn_iff_continuous_domRestrict.1 hk
    have h3 := (h2.tendsto (τ ω)).comp ((tendsto_grid hT (τ ω)).mono_right nhdsWithin_le_nhds)
    exact (h1.sub h3).max tendsto_const_nhds
  have hmeas : AEStronglyMeasurable (fun ω => max (M.F (τ ω) ω - k (τ ω)) 0) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun N => (hfi N).aestronglyMeasurable) hlim
  have hC0 : 0 ≤ C := (integral_nonneg fun _ => le_max_right _ _).trans (hfC 0)
  have heq := integral_eq_lintegral_of_nonneg_ae
    (f := fun ω => max (M.F (τ ω) ω - k (τ ω)) 0) (ae_of_all _ fun _ => le_max_right _ _) hmeas
  rw [payoff, heq]
  refine ENNReal.toReal_le_of_le_ofReal hC0 ?_
  calc ∫⁻ ω, ENNReal.ofReal (max (M.F (τ ω) ω - k (τ ω)) 0) ∂μ
      = ∫⁻ ω, liminf (fun N => ENNReal.ofReal (f N ω)) atTop ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hlim] with ω hω
        exact ((ENNReal.continuous_ofReal.tendsto _).comp hω).liminf_eq.symm
    _ ≤ liminf (fun N => ∫⁻ ω, ENNReal.ofReal (f N ω) ∂μ) atTop :=
        lintegral_liminf_le' fun N => (hfi N).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    _ ≤ ENNReal.ofReal C := by
        refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
        obtain ⟨N, hN⟩ := hb.exists
        refine hN.trans ?_
        rw [← ofReal_integral_eq_lintegral_ofReal (hfi N) (ae_of_all _ fun _ => le_max_right _ _)]
        exact ENNReal.ofReal_le_ofReal (hfC N)

section Profile

variable {K Δ : ℝ} {k : ℝ → ℝ}

theorem profile_ge (hT : 0 < T) (hk : IsProfile K Δ T k) (t : Set.Icc (0 : ℝ) T) : K - Δ ≤ k t := by
  rw [← hk.2.2.1]
  exact hk.2.1 ⟨le_rfl, hT.le⟩ t.2 t.2.1

theorem grid_strikes (hT : 0 < T) (hk : IsProfile K Δ T k) (N : ℕ) :
    Monotone (fun i : Fin (N + 1 + 1) => k (grid hT N i.succ)) ∧
      k (grid hT N (Fin.succ 0)) = K - Δ ∧ k (grid hT N (Fin.last (N + 1)).succ) = K := by
  refine ⟨fun i j hij => hk.2.1 (grid hT N _).2 (grid hT N _).2
    (grid_monotone hT N (Fin.succ_le_succ_iff.2 hij)), ?_, ?_⟩
  · rw [← hk.2.2.1, grid_succ]
    simp
  · rw [← hk.2.2.2, grid_succ]
    congr 1
    simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
    field_simp

theorem payoff_le_initial (M : ContinuousMarket.{v} μ T F₀) (hΔK : Δ < K) (hT : 0 < T)
    (hk : IsProfile K Δ T k) {τ : Ω → Set.Icc (0 : ℝ) T} (hτ : M.IsExerciseRule τ) :
    M.payoff k τ ≤ F₀ := by
  refine M.payoff_le_of_grid hT hk.1 (fun N => ?_) hτ
  obtain ⟨h1, h2, -⟩ := grid_strikes hT hk N
  have h := (M.restrict (grid hT N) (grid_monotone hT N) (grid_zero hT N)).american_le_cost h1
    (by rw [h2]; linarith)
    (isHedge_stock fun i => (sub_pos.2 hΔK).le.trans (profile_ge hT hk _)) le_rfl
  simpa using h

/-- The part of `american_isLUB` about continuous time. -/
theorem isLUB_american (M : ContinuousMarket.{v} μ T F₀) (hΔK : Δ < K) (hT : 0 < T)
    (hk : IsProfile K Δ T k) :
    IsLUB {x | ∃ τ : Ω → Set.Icc (0 : ℝ) T, M.IsExerciseRule τ ∧ x = M.payoff k τ}
      (M.american k) :=
  isLUB_csSup ⟨_, fun _ => ⟨0, le_rfl, hT.le⟩, fun _ => MeasurableSet.const _, rfl⟩
    ⟨F₀, by rintro _ ⟨τ, hτ, rfl⟩; exact M.payoff_le_initial hΔK hT hk hτ⟩

theorem bddAbove_european (M : ContinuousMarket.{v} μ T F₀) (hΔK : Δ < K) (hT : 0 < T)
    (hk : IsProfile K Δ T k) : BddAbove (Set.range (M.european k)) := by
  refine ⟨F₀, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact M.european_le hT.le t ((sub_pos.2 hΔK).le.trans (profile_ge hT hk t))

theorem european_zero (M : ContinuousMarket.{v} μ T F₀) (hT : 0 < T) (hk : IsProfile K Δ T k) :
    M.european k ⟨0, le_rfl, hT.le⟩ = max (F₀ - (K - Δ)) 0 := by
  have := M.prob
  rw [← hk.2.2.1, european, integral_congr_ae (g := fun _ => max (F₀ - k 0) 0)]
  · simp
  · filter_upwards [M.start ⟨0, le_rfl, hT.le⟩ rfl] with ω hω
    rw [hω]

/-- The upper bound of Theorem 4. -/
theorem american_le_sharpConst {S : ℝ} (M : ContinuousMarket.{v} μ T (S - Δ)) (hΔ : 0 < Δ)
    (hΔK : Δ < K) (hS : K < S) (hT : 0 < T) (hk : IsProfile K Δ T k) :
    M.american k ≤ sharpConst K S Δ * M.black k := by
  have hK : 0 < K := hΔ.trans hΔK
  refine (M.isLUB_american hΔK hT hk).2 ?_
  rintro _ ⟨τ, hτ, rfl⟩
  refine M.payoff_le_of_grid hT hk.1 (fun N => ?_) hτ
  obtain ⟨h1, h2, h3⟩ := grid_strikes hT hk N
  obtain ⟨σ, hσ, h⟩ := (sharpConst_isLeast K S Δ hΔ hΔK hS).1
  have h4 := (M.restrict (grid hT N) (grid_monotone hT N) (grid_zero hT N)).american_le_bracket h1
    (by rw [h2]; linarith) (by rw [h2]; linarith) hσ (b := M.black k)
    fun i => le_ciSup (M.bddAbove_european hΔK hT hk) (grid hT N i.succ)
  rw [h2, h3] at h4
  have h5 : S - Δ - (K - Δ) = S - K := by ring
  have h6 : (K - Δ) / K = 1 - Δ / K := by field_simp
  have h7 : bracket ((K - Δ) / (S - K)) (1 - Δ / K) σ = sharpConst K S Δ - 1 := h
  rwa [h5, h6, h7, add_sub_cancel] at h4

end Profile

end ContinuousMarket

/-! ## Embedding of a market with finitely many dates -/

section Embed

variable {T F₀ : ℝ} {n : ℕ}

/-- The number of indices `i` with `t i ≤ s`: how many exercise times have been reached by time `s`.
-/
noncomputable def reached (t : Fin (n + 1) → Set.Icc (0 : ℝ) T) (s : Set.Icc (0 : ℝ) T) :
    Fin (n + 2) :=
  ⟨(Finset.univ.filter fun i => t i ≤ s).card, by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin (n + 1))) fun i => t i ≤ s
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega⟩

theorem succ_le_reached {t : Fin (n + 1) → Set.Icc (0 : ℝ) T} (ht : StrictMono t)
    (s : Set.Icc (0 : ℝ) T) (i : Fin (n + 1)) : i.succ ≤ reached t s ↔ t i ≤ s := by
  rw [Fin.le_def, Fin.val_succ, reached]
  constructor
  · intro h
    by_contra hcon
    have h1 : (Finset.univ.filter fun j => t j ≤ s) ⊆ Finset.Iio i := by
      intro j hj
      rw [Finset.mem_Iio]
      by_contra h2
      exact hcon ((ht.monotone (not_lt.1 h2)).trans (Finset.mem_filter.1 hj).2)
    have h2 := Finset.card_le_card h1
    rw [Fin.card_Iio] at h2
    simp only at h
    omega
  · intro h
    have h1 : Finset.Iic i ⊆ Finset.univ.filter fun j => t j ≤ s := fun j hj =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (ht.monotone (Finset.mem_Iic.1 hj)).trans h⟩
    have h2 := Finset.card_le_card h1
    rwa [Fin.card_Iic] at h2

theorem reached_mono (t : Fin (n + 1) → Set.Icc (0 : ℝ) T) : Monotone (reached t) := by
  intro s s' h
  rw [Fin.le_def, reached, reached]
  exact Finset.card_le_card (s := Finset.univ.filter fun i => t i ≤ s)
    (t := Finset.univ.filter fun i => t i ≤ s') fun i hi => Finset.mem_filter.2 
      ⟨Finset.mem_univ i, (Finset.mem_filter.1 hi).2.trans h⟩

theorem reached_time {t : Fin (n + 1) → Set.Icc (0 : ℝ) T} (ht : StrictMono t) (i : Fin (n + 1)) :
    reached t (t i) = i.succ := by
  refine le_antisymm ?_ ((succ_le_reached ht _ i).2 le_rfl)
  rcases Fin.eq_zero_or_eq_succ (reached t (t i)) with h | ⟨j, h⟩
  · rw [h]
    exact Fin.zero_le _
  · rw [h]
    exact Fin.succ_le_succ_iff.2 (ht.le_iff_le.1 ((succ_le_reached ht _ j).1 h.ge))

theorem reached_zero {t : Fin (n + 1) → Set.Icc (0 : ℝ) T} (h0 : ∀ i, 0 < (t i : ℝ))
    {s : Set.Icc (0 : ℝ) T} (hs : (s : ℝ) = 0) : reached t s = 0 := by
  rw [Fin.ext_iff, reached]
  simp only [Fin.val_zero, Finset.card_eq_zero]
  refine Finset.filter_false_of_mem fun i _ h => ?_
  have h1 : (t i : ℝ) ≤ s := h
  linarith [h0 i]

/-- The market `M` with exercise date `i` placed at the time `t i > 0`. The process and the
information are constant between these times, and the process equals its initial value before the
first one. -/
noncomputable def embed {μ : Measure Ω} (M : Market.{v} μ n F₀) (t : Fin (n + 1) → Set.Icc (0 : ℝ) T)
    (h0 : ∀ i, 0 < (t i : ℝ)) : ContinuousMarket.{v} μ T F₀ where
  prob := M.prob
  ℱ := ⟨fun s => M.ℱ (reached t s), fun _ _ h => M.ℱ.mono (reached_mono t h), fun _ => M.ℱ.le _⟩
  F := fun s => M.F (reached t s)
  martingale := ⟨fun s => M.martingale.1 _, fun _ _ h => M.martingale.2 _ _ (reached_mono t h)⟩
  nonneg := fun s => M.nonneg _
  right_continuous := ae_of_all _ fun ω s => by
    have h : ∀ᶠ s' in 𝓝[≥] s, reached t s' = reached t s := by
      have h1 : ∀ᶠ s' in 𝓝[≥] s, ∀ i, s < t i → s' < t i := by
        rw [eventually_all]
        intro i
        by_cases h : s < t i
        · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with s' hs' _ using hs'
        · exact Eventually.of_forall fun _ h' => absurd h' h
      filter_upwards [h1, self_mem_nhdsWithin] with s' h2 h3
      rw [Fin.ext_iff, reached, reached]
      simp only
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h4 => not_lt.1 fun h5 => absurd (h2 i h5) (not_lt.2 h4), fun h4 => h4.trans h3⟩
    have hc : ContinuousWithinAt (fun _ => M.F (reached t s) ω) (Set.Ici s) s :=
      continuousWithinAt_const
    refine hc.congr_of_eventuallyEq ?_ rfl
    filter_upwards [h] with s' hs'
    rw [hs']
  trivial_init := fun s hs => by
    change ∀ A : Set Ω, MeasurableSet[M.ℱ (reached t s)] A → _
    rw [reached_zero h0 hs]
    exact M.trivial_init
  start := fun s hs => by
    rw [reached_zero h0 hs]
    exact M.start

variable {K Δ : ℝ} {k : ℝ → ℝ} {t : Fin (n + 1) → Set.Icc (0 : ℝ) T}

theorem embed_european_time (M : Market.{v} μ n F₀) (ht : StrictMono t) (h0 : ∀ i, 0 < (t i : ℝ))
    (i : Fin (n + 1)) : (embed M t h0).european k (t i) = M.european (fun i => k (t i)) i := by
  have h : (embed M t h0).F (t i) = M.F i.succ := by
    change M.F (reached t (t i)) = _
    rw [reached_time ht]
  rw [ContinuousMarket.european, h]
  rfl

/-- The European prices of the embedded market at all times. -/
theorem embed_european_le (M : Market.{v} μ n F₀) (hT : 0 < T) (hk : IsProfile K Δ T k)
    (ht : StrictMono t) (h0 : ∀ i, 0 < (t i : ℝ)) {b : ℝ} (hb : max (F₀ - (K - Δ)) 0 ≤ b)
    (hE : ∀ i, M.european (fun i => k (t i)) i ≤ b) (s : Set.Icc (0 : ℝ) T) :
    (embed M t h0).european k s ≤ b := by
  have := M.prob
  rcases Fin.eq_zero_or_eq_succ (reached t s) with h | ⟨i, h⟩
  · refine le_trans ?_ hb
    have h1 : (embed M t h0).european k s = max (F₀ - k s) 0 := by
      rw [ContinuousMarket.european, integral_congr_ae (g := fun _ => max (F₀ - k s) 0)]
      · simp
      · filter_upwards [M.start] with ω hω
        change max (M.F (reached t s) ω - k s) 0 = _
        rw [h, hω]
    rw [h1]
    exact max_le_max (by linarith [ContinuousMarket.profile_ge hT hk s]) le_rfl
  · refine le_trans ?_ (hE i)
    have h1 : t i ≤ s := (succ_le_reached ht s i).1 h.ge
    have h2 : k (t i) ≤ k s := hk.2.1 (t i).2 s.2 h1
    have h3 : (embed M t h0).european k s = ∫ ω, max (M.F i.succ ω - k s) 0 ∂μ := by
      rw [ContinuousMarket.european]
      change ∫ ω, max (M.F (reached t s) ω - k s) 0 ∂μ = _
      rw [h]
    rw [h3]
    exact integral_mono (M.integrable_call _ _) (M.integrable_call _ _) fun ω =>
      max_le_max (by linarith) le_rfl

/-- Every rule for finitely many dates is a rule in the embedded market. -/
theorem le_embed_american (M : Market.{v} μ n F₀) (hΔK : Δ < K) (hT : 0 < T)
    (hk : IsProfile K Δ T k) (ht : StrictMono t) (h0 : ∀ i, 0 < (t i : ℝ)) :
    M.american (fun i => k (t i)) ≤ (embed M t h0).american k := by
  refine (M.isLUB_american _).2 ?_
  rintro _ ⟨τ, hτ, rfl⟩
  refine ((embed M t h0).isLUB_american hΔK hT hk).1 ⟨fun ω => t (τ ω), fun s => ?_, ?_⟩
  · change MeasurableSet[M.ℱ (reached t s)] {ω | t (τ ω) ≤ s}
    have e : {ω | t (τ ω) ≤ s} = {ω | (τ ω).succ ≤ reached t s} := by
      ext ω
      exact (succ_le_reached ht s (τ ω)).symm
    rw [e]
    rcases Fin.eq_zero_or_eq_succ (reached t s) with h | ⟨i, h⟩
    · have e2 : {ω | (τ ω).succ ≤ reached t s} = ∅ := by
        ext ω
        simp [h]
      rw [e2]
      exact @MeasurableSet.empty _ (M.ℱ (reached t s))
    · rw [h]
      have e2 : {ω | (τ ω).succ ≤ i.succ} = {ω | τ ω ≤ i} := by
        ext ω
        exact Fin.succ_le_succ_iff
      rw [e2]
      exact hτ i
  · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    change _ = max (M.F (reached t (t (τ ω))) ω - k (t (τ ω))) 0
    rw [reached_time ht]

/-- The choice of exercise times in the lower bound of Theorem 4: they start close to `0` and their
strikes are equally spaced. -/
theorem exists_times (hΔ : 0 < Δ) (hT : 0 < T) (hk : IsProfile K Δ T k) {η : ℝ} (hη : 0 < η) (n : ℕ) :
    ∃ t : Fin (n + 2) → Set.Icc (0 : ℝ) T, StrictMono t ∧ (∀ i, 0 < (t i : ℝ)) ∧
      StrictMono (fun i => k (t i)) ∧ k (t 0) < K - Δ + η ∧ k (t (Fin.last (n + 1))) = K ∧
      ∀ l : Fin (n + 1), k (t l.succ) - k (t l.castSucc) ≤ Δ / (n + 1) := by
  obtain ⟨hc, hm, h0, h1⟩ := hk
  obtain ⟨t₀, ht₀, ht₀T, hkt₀⟩ : ∃ t₀, 0 < t₀ ∧ t₀ < T ∧ k t₀ < K - Δ + min η Δ := by
    have h2 : ∀ᶠ s in 𝓝[Set.Icc 0 T] 0, k s < K - Δ + min η Δ :=
      (hc 0 ⟨le_rfl, hT.le⟩).tendsto.eventually (gt_mem_nhds (by
        rw [h0]
        linarith [lt_min hη hΔ]))
    have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Set.Ioo 0 T := Ioo_mem_nhdsGT hT
    have h4 : 𝓝[Set.Ioo 0 T] (0 : ℝ) ≤ 𝓝[Set.Icc 0 T] 0 := nhdsWithin_mono _ Set.Ioo_subset_Icc_self
    have h5 : 𝓝[Set.Ioo 0 T] (0 : ℝ) = 𝓝[>] 0 := nhdsWithin_Ioo_eq_nhdsGT hT
    obtain ⟨s, hs1, hs2⟩ := (h3.and (h5 ▸ h4 h2)).exists
    exact ⟨s, hs1.1, hs1.2, hs2⟩
  have hlow : K - Δ ≤ k t₀ := h0 ▸ hm ⟨le_rfl, hT.le⟩ ⟨ht₀.le, ht₀T.le⟩ ht₀.le
  have hkK : k t₀ < K := by linarith [min_le_right η Δ]
  set d := (K - k t₀) / (n + 1) with hd
  have hd0 : 0 < d := div_pos (by linarith) (by positivity)
  have hdn : ((n : ℝ) + 1) * d = K - k t₀ := by
    rw [hd]
    field_simp
  have hex : ∀ i : Fin (n + 2), ∃ s ∈ Set.Icc t₀ T, k s = k t₀ + (i : ℕ) * d := by
    intro i
    have h2 : (((i : ℕ)) : ℝ) ≤ n + 1 := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    have h3 : k t₀ + (i : ℕ) * d ∈ Set.Icc (k t₀) (k T) := by
      constructor
      · have : 0 ≤ ((i : ℕ) : ℝ) * d := by positivity
        linarith
      · rw [h1]
        have := mul_le_mul_of_nonneg_right h2 hd0.le
        linarith
    exact intermediate_value_Icc ht₀T.le (hc.mono (Set.Icc_subset_Icc_left ht₀.le)) h3
  choose s hs hks using hex
  let t : Fin (n + 2) → Set.Icc (0 : ℝ) T := fun i => ⟨s i, ht₀.le.trans (hs i).1, (hs i).2⟩
  have hkmono : StrictMono fun i => k (t i) := by
    intro i j hij
    change k (s i) < k (s j)
    rw [hks, hks]
    have h2 : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
    linarith [mul_lt_mul_of_pos_right h2 hd0]
  refine ⟨t, fun i j hij => ?_, fun i => ht₀.trans_le (hs i).1, hkmono, ?_, ?_, fun l => ?_⟩
  · by_contra hcon
    exact absurd (hm (t j).2 (t i).2 (not_lt.1 hcon)) (not_le.2 (hkmono hij))
  · change k (s 0) < _
    rw [hks]
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
    linarith [min_le_left η Δ]
  · change k (s _) = _
    rw [hks]
    simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
    linarith
  · change k (s _) - k (s _) ≤ _
    rw [hks, hks]
    have h2 : k t₀ + ((l.succ : Fin (n + 2)) : ℕ) * d - (k t₀ + ((l.castSucc : Fin (n + 2)) : ℕ) * d) =
        d := by
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      ring
    rw [h2]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end Embed

/-- The American price is a finite supremum: it is the least upper bound of the values of the
exercise rules, in every market with finitely many exercise dates and arbitrary strikes, and in
every market in continuous time whose strikes are a profile for a total `0 < Δ < K` on `[0, T]`,
`T > 0`. For such a profile the European prices are bounded, so their supremum is finite too. -/
theorem american_isLUB.{u} :
    (∀ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (n : ℕ) (F₀ : ℝ)
        (M : Market.{u} μ n F₀) (k : Fin (n + 1) → ℝ),
      IsLUB {x | ∃ τ : Ω → Fin (n + 1), M.IsExerciseRule τ ∧ x = M.payoff k τ}
        (M.american k)) ∧
    (∀ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (K Δ T F₀ : ℝ) (k : ℝ → ℝ)
        (M : ContinuousMarket.{u} μ T F₀),
      0 < Δ → Δ < K → 0 < T → IsProfile K Δ T k →
      IsLUB {x | ∃ τ : Ω → Set.Icc (0 : ℝ) T, M.IsExerciseRule τ ∧ x = M.payoff k τ}
        (M.american k) ∧
      BddAbove (Set.range (M.european k))) :=
  ⟨fun _ _ _ _ _ M k => M.isLUB_american k, fun _ _ _ _ _ _ _ _ M _ hΔK hT hk =>
    ⟨M.isLUB_american hΔK hT hk, M.bddAbove_european hΔK hT hk⟩⟩

/-- One ratio near `M` in continuous time, with an explicit error in the parameter `δ`. -/
theorem exists_continuous_ratio {K S Δ T : ℝ} {k : ℝ → ℝ} (hΔ : 0 < Δ) (hΔK : Δ < K) (hS : K < S)
    (hT : 0 < T) (hk : IsProfile K Δ T k) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hδ1 : (K - Δ) / (S - K) * (δ / (1 - Δ / K)) ≤ 1) :
    ∃ r ∈ continuousRatioSet.{v} S Δ T k,
      (1 - δ) * ((sharpConst K S Δ - (K - Δ) / (S - K) * (δ / (1 - Δ / K))) *
        (1 - δ * K / (S - K))) ≤ r := by
  have hK : 0 < K := hΔ.trans hΔK
  have hB : 0 < S - K := sub_pos.2 hS
  have hp := ratio_mem hΔ hΔK
  have ha := slope_pos hΔK hS
  obtain ⟨n, hn⟩ := exists_nat_gt (Δ / (δ * K))
  have hδK : 0 < δ * K := mul_pos hδ.1 hK
  obtain ⟨t, ht, ht0, hkm, hk0, hkl, hmesh⟩ := exists_times hΔ hT hk (lt_min hδK hB) n
  have hlow : ∀ i, K - Δ ≤ k (t i) := fun i => ContinuousMarket.profile_ge hT hk _
  have hk0' : 0 < k (t 0) := by linarith [hlow 0]
  have h1 : k (t 0) < K - Δ + δ * K := hk0.trans_le (by linarith [min_le_left (δ * K) (S - K)])
  have h2 : k (t 0) < S - Δ := hk0.trans_le (by linarith [min_le_right (δ * K) (S - K)])
  set e := (K - Δ) / (S - K) * (δ / (1 - Δ / K)) with he
  have hcost : ∀ (s : ℝ) (w : Fin (n + 1) → ℝ), IsHedge (fun i => k (t i)) s w →
      sharpConst K S Δ - 1 - e ≤ k (t 0) / (S - Δ - k (t 0)) * s + ∑ l, w l := by
    intro s w hw
    have h3 := sInf_bracket_le_cost hkm.monotone hk0' hw ha hp hδ.1
      (by
        rw [hkl, div_le_iff₀ hK, add_mul, sub_mul, div_mul_cancel₀ _ hK.ne', one_mul]
        exact h1.le)
      (fun l => by
        rw [hkl, div_le_iff₀ hK, add_mul, div_mul_cancel₀ _ hK.ne']
        have h4 : Δ / (n + 1) ≤ δ * K := by
          rw [div_lt_iff₀ hδK] at hn
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        linarith [hmesh l])
    have h4 : (K - Δ) / (S - K) ≤ k (t 0) / (S - Δ - k (t 0)) :=
      div_le_div₀ hk0'.le (hlow 0) (by linarith) (by linarith [hlow 0])
    have h5 := mul_le_mul_of_nonneg_right h4 hw.s_nonneg
    have h6 : sharpConst K S Δ - 1 =
        sInf (bracket ((K - Δ) / (S - K)) (1 - Δ / K) '' Set.Ico 0 1) := add_sub_cancel_left _ _
    rw [h6]
    linarith
  obtain ⟨Ω, _, μ, M, hE, hA⟩ := exists_market_of_cost.{v} hkm hk0' h2 hcost hδ
  have hmax : max (S - Δ - (K - Δ)) 0 = S - K := by
    rw [max_eq_left (by linarith)]
    ring
  have hblack : (embed M t ht0).black k = S - K := by
    have hle := embed_european_le M hT hk ht ht0 (b := S - K) hmax.le
      fun i => (hE i).le.trans (by linarith [hlow 0])
    have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT.le⟩⟩
    refine le_antisymm (ciSup_le hle) ?_
    rw [← hmax, ← (embed M t ht0).european_zero hT hk]
    exact le_ciSup ((embed M t ht0).bddAbove_european hΔK hT hk) _
  refine ⟨_, ⟨Ω, _, μ, embed M t ht0, hblack ▸ hB, rfl⟩, ?_⟩
  rw [hblack, le_div_iff₀ hB]
  refine le_trans ?_ (hA.trans (le_embed_american M hΔK hT hk ht ht0))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith [hδ.2])
  have h7 : 1 + (sharpConst K S Δ - 1 - e) = sharpConst K S Δ - e := by ring
  have h8 : (1 - δ * K / (S - K)) * (S - K) = S - K - δ * K := by
    rw [sub_mul, div_mul_cancel₀ _ hB.ne', one_mul]
  rw [h7, mul_assoc, h8]
  refine mul_le_mul_of_nonneg_left (by linarith) ?_
  have h9 := le_sharpConst (K := K) (S := S) (Δ := Δ) (c := 0) fun σ hσ =>
    add_nonneg (mul_nonneg ha.le (by linarith [hσ.2])) (waitQuantile_nonneg σ _)
  linarith

/-- **Theorem 4.** Let dividends with total `Δ` be paid continuously along the profile `k`, and let
exercise be allowed at every time in `[0, T]`. The supremum of the ratio over all markets in which
Black's approximation is positive is `M(K, S, Δ)` if `S > K`, and `+∞` if `S ≤ K`. So it does not
depend on the profile beyond its total. -/
theorem continuous_dividends.{u} (K S Δ T : ℝ) (k : ℝ → ℝ) (hΔ : 0 < Δ) (hΔK : Δ < K)
    (hΔS : Δ < S) (hT : 0 < T) (hk : IsProfile K Δ T k) :
    (K < S → IsLUB (continuousRatioSet.{u} S Δ T k) (sharpConst K S Δ)) ∧
    (S ≤ K → ¬ BddAbove (continuousRatioSet.{u} S Δ T k)) := by
  refine ⟨fun hS => ⟨?_, fun b hb => ?_⟩, fun hS => ?_⟩
  · rintro _ ⟨Ω, _, μ, M, hpos, rfl⟩
    exact (div_le_iff₀ hpos).2 (M.american_le_sharpConst hΔ hΔK hS hT hk)
  · have hcont : Continuous fun δ : ℝ => (1 - δ) * ((sharpConst K S Δ -
        (K - Δ) / (S - K) * (δ / (1 - Δ / K))) * (1 - δ * K / (S - K))) := by fun_prop
    have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simp only [sub_zero, zero_div, mul_zero, zero_mul, mul_one, one_mul] at hlim
    refine le_of_tendsto hlim ?_
    have hsmall : ∀ᶠ δ : ℝ in 𝓝[>] 0, (K - Δ) / (S - K) * (δ / (1 - Δ / K)) < 1 := by
      have h1 : Continuous fun δ : ℝ => (K - Δ) / (S - K) * (δ / (1 - Δ / K)) := by fun_prop
      refine ((h1.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds ?_)
      simp
    filter_upwards [hsmall, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with δ h1 h2
    obtain ⟨r, hr, h3⟩ := exists_continuous_ratio.{u} hΔ hΔK hS hT hk h2 h1.le
    exact h3.trans (hb hr)
  · rintro ⟨b, hb⟩
    obtain ⟨n, hn⟩ := exists_nat_gt b
    obtain ⟨t, ht, ht0, hkm, -, -, -⟩ := exists_times hΔ hT hk one_pos n
    have hlow : ∀ i, K - Δ ≤ k (t i) := fun i => ContinuousMarket.profile_ge hT hk _
    obtain ⟨Ω, _, μ, M, c, hc, hE, hA⟩ := exists_market_of_le_strike.{u} hkm
      (by linarith [hlow 0]) (F₀ := S - Δ) (by linarith) (by linarith [hlow 0])
    have hblack : (embed M t ht0).black k = c := by
      have hle := embed_european_le M hT hk ht ht0 (b := c)
        (by rw [max_eq_right (by linarith)]; exact hc.le) fun i => (hE i).le
      have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT.le⟩⟩
      refine le_antisymm (ciSup_le hle) ?_
      rw [← hE 0, ← embed_european_time M ht ht0]
      exact le_ciSup ((embed M t ht0).bddAbove_european hΔK hT hk) _
    have h1 := hb ⟨Ω, _, μ, embed M t ht0, hblack ▸ hc, rfl⟩
    have h2 := hA.trans (le_embed_american M hΔK hT hk ht ht0)
    rw [hblack, div_le_iff₀ hc] at h1
    have h3 := le_of_mul_le_mul_right (h2.trans h1) hc
    push_cast at h3
    linarith

end AmericanCallSharpCeilingBlackQuotes
