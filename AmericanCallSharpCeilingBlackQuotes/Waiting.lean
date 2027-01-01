/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallSharpCeilingBlackQuotes.Defs
public import Mathlib.Probability.CDF
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# First facts about the waiting time

The waiting-time law is a probability law, the waiting time is positive with probability `σ`, and
the minimum that defines the quantile is attained.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace AmericanCallSharpCeilingBlackQuotes

/-- Needed for every statement about the total mass of the waiting-time law. -/
theorem isProbabilityMeasure_geometricLaw {σ : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) :
    IsProbabilityMeasure (geometricLaw σ) := by
  have h : HasSum (fun k : ℕ => (1 - σ) * σ ^ k) 1 := by
    have h0 := (hasSum_geometric_of_lt_one hσ.1 hσ.2).mul_left (1 - σ)
    rwa [mul_inv_cancel₀ (by linarith [hσ.2])] at h0
  exact h.isProbabilityMeasure_sum_dirac
    fun k => mul_nonneg (by linarith [hσ.2]) (pow_nonneg hσ.1 k)

theorem geometricLaw_singleton (σ : ℝ) (k : ℕ) :
    geometricLaw σ {k} = ENNReal.ofReal ((1 - σ) * σ ^ k) := by
  rw [geometricLaw, Measure.sum_smul_dirac_singleton]

/-- The random sum is a measurable function of the count and the uniform variables. -/
theorem measurable_waitingSum (σ : ℝ) :
    Measurable fun x : ℕ × (ℕ → unitInterval) =>
      σ * ∑ i ∈ Finset.range x.1, (x.2 i : ℝ) := by
  refine measurable_from_prod_countable_right fun k => ?_
  exact (Finset.measurable_sum (Finset.range k) fun i _ =>
    measurable_subtype_coe.comp (measurable_pi_apply i)).const_mul σ

theorem isProbabilityMeasure_waitingLaw {σ : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) :
    IsProbabilityMeasure (waitingLaw σ) := by
  have := isProbabilityMeasure_geometricLaw hσ
  exact (Measure.isProbabilityMeasure_map_iff (measurable_waitingSum σ).aemeasurable).2 inferInstance

theorem waitTail_nonneg (σ t : ℝ) : 0 ≤ waitTail σ t := measureReal_nonneg

/-- The value `y(0) = σ` in Lemma 1(a) of the written proof. -/
theorem waitTail_zero {σ : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) : waitTail σ 0 = σ := by
  have := isProbabilityMeasure_geometricLaw hσ
  rcases hσ.1.eq_or_lt with h0 | h0
  · subst h0
    simp [waitTail, waitingLaw, measureReal_def, Measure.map_const]
  have hU : ∀ᵐ u ∂(Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)),
      u 0 ≠ 0 :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure unitInterval))
      0).quasiMeasurePreserving.ae (Measure.ae_ne volume 0)
  have hP : ∀ᵐ x ∂((geometricLaw σ).prod
      (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval))), x.2 0 ≠ 0 :=
    Measure.quasiMeasurePreserving_snd.ae hU
  have hset : (fun x : ℕ × (ℕ → unitInterval) =>
        σ * ∑ i ∈ Finset.range x.1, (x.2 i : ℝ)) ⁻¹' Set.Ioi 0
      =ᵐ[(geometricLaw σ).prod
        (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval))]
      ({0}ᶜ : Set ℕ) ×ˢ Set.univ := by
    filter_upwards [hP] with x hx
    apply propext
    change 0 < σ * ∑ i ∈ Finset.range x.1, (x.2 i : ℝ) ↔ x ∈ ({0}ᶜ : Set ℕ) ×ˢ Set.univ
    simp only [Set.mem_prod, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_univ, and_true]
    constructor
    · intro h hx0
      simp [hx0] at h
    · intro h
      refine mul_pos h0 (Finset.sum_pos' (fun i _ => (x.2 i).2.1)
        ⟨0, Finset.mem_range.2 (Nat.pos_of_ne_zero h), ?_⟩)
      exact lt_of_le_of_ne (x.2 0).2.1 fun h' => hx (Subtype.ext h'.symm)
  rw [waitTail, waitingLaw, measureReal_def,
    Measure.map_apply (measurable_waitingSum σ) measurableSet_Ioi, measure_congr hset,
    Measure.prod_prod, measure_univ, mul_one,
    prob_compl_eq_one_sub (measurableSet_singleton 0), geometricLaw_singleton, pow_zero, mul_one,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith [hσ.2]),
    ENNReal.toReal_ofReal (by linarith)]
  ring

/-- For a probability law on the line and every positive level, there is a least nonnegative point at which the tail is
at most that level. The tail need not take the level as a value. -/
theorem isLeast_tail (π : Measure ℝ) [IsProbabilityMeasure π] {x : ℝ} (hx : 0 < x) :
    IsLeast {t | 0 ≤ t ∧ π.real (Set.Ioi t) ≤ x} (sInf {t | 0 ≤ t ∧ π.real (Set.Ioi t) ≤ x}) := by
  have htail : ∀ t, π.real (Set.Ioi t) = 1 - ProbabilityTheory.cdf π t := fun t => by
    rw [ProbabilityTheory.cdf_eq_real, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  have hbdd : BddBelow {t | 0 ≤ t ∧ π.real (Set.Ioi t) ≤ x} := ⟨0, fun t ht => ht.1⟩
  have hne : {t | 0 ≤ t ∧ π.real (Set.Ioi t) ≤ x}.Nonempty := by
    have h1 := (ProbabilityTheory.tendsto_cdf_atTop π).eventually
      (lt_mem_nhds (show 1 - x < 1 by linarith))
    obtain ⟨t, ht, ht0⟩ := (h1.and (eventually_ge_atTop 0)).exists
    exact ⟨t, ht0, by rw [htail]; linarith⟩
  refine ⟨⟨le_csInf hne fun t ht => ht.1, ?_⟩, fun t ht => csInf_le hbdd ht⟩
  set q := sInf {t | 0 ≤ t ∧ π.real (Set.Ioi t) ≤ x} with hq
  have hright : Tendsto (ProbabilityTheory.cdf π) (𝓝[>] q) (𝓝 (ProbabilityTheory.cdf π q)) :=
    ((ProbabilityTheory.cdf π).right_continuous q).mono_left
      (nhdsWithin_mono q Set.Ioi_subset_Ici_self)
  rw [htail]
  have hge : 1 - x ≤ ProbabilityTheory.cdf π q := by
    refine ge_of_tendsto hright ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt hne (show sInf _ < t from ht)
    have := ProbabilityTheory.monotone_cdf π hst.le
    have h2 := hs.2
    rw [htail] at h2
    linarith
  linarith

/-- The minimum that defines the quantile `q_σ(x)` is attained, for `0 ≤ σ < 1` and
`0 < x ≤ 1`. -/
theorem waitQuantile_isLeast (σ x : ℝ) (hσ : σ ∈ Set.Ico (0 : ℝ) 1) (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    IsLeast {t | 0 ≤ t ∧ waitTail σ t ≤ x} (waitQuantile σ x) := by
  have := isProbabilityMeasure_waitingLaw hσ
  exact isLeast_tail (waitingLaw σ) hx.1

theorem waitQuantile_nonneg (σ x : ℝ) : 0 ≤ waitQuantile σ x :=
  Real.sInf_nonneg fun _ ht => ht.1

/-- The vanishing of `T_σ` on `[σ, 1]`, which the written proof reads off Lemma 1(a). -/
theorem waitQuantile_eq_zero {σ x : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) (hx : σ ≤ x) :
    waitQuantile σ x = 0 :=
  le_antisymm (csInf_le ⟨0, fun _ ht => ht.1⟩ ⟨le_rfl, (waitTail_zero hσ).trans_le hx⟩)
    (waitQuantile_nonneg σ x)

/-- The positivity of `T_σ` on `(0, σ)`, which the written proof reads off Lemma 1(a). -/
theorem waitQuantile_pos {σ x : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) (hx0 : 0 < x) (hx : x < σ) :
    0 < waitQuantile σ x := by
  refine lt_of_le_of_ne (waitQuantile_nonneg σ x) fun h => ?_
  have h1 := (waitQuantile_isLeast σ x hσ ⟨hx0, (hx.trans hσ.2).le⟩).1.2
  rw [← h, waitTail_zero hσ] at h1
  linarith

end AmericanCallSharpCeilingBlackQuotes
