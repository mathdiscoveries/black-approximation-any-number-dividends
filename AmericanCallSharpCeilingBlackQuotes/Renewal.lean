/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallSharpCeilingBlackQuotes.Waiting
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp

/-!
# The renewal equation of the waiting time

The tail `y(t) = P(W_σ > t)` equals `∫_{t-σ}^t y` for `t ≥ 0`, and `1` for `t < 0` (Lemma 1(a) of
the written proof). A bounded measurable solution of the homogeneous equation that vanishes for `t <
0` is zero, so the equation determines the tail.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory

namespace AmericanCallSharpCeilingBlackQuotes

/-- The law of the infinite sequence of uniform variables. -/
noncomputable abbrev uniforms : Measure (ℕ → unitInterval) :=
  Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval)

/-- The tail of the sum of `k` uniform variables, scaled by `σ`. -/
noncomputable def sumTail (σ : ℝ) (k : ℕ) (t : ℝ) : ENNReal :=
  uniforms {u | t < σ * ∑ i ∈ Finset.range k, (u i : ℝ)}

theorem measurable_partialSum (k : ℕ) :
    Measurable fun u : ℕ → unitInterval => ∑ i ∈ Finset.range k, (u i : ℝ) :=
  Finset.measurable_sum (Finset.range k) fun i _ =>
    measurable_subtype_coe.comp (measurable_pi_apply i)

theorem sumTail_antitone (σ : ℝ) (k : ℕ) : Antitone (sumTail σ k) :=
  fun _ _ h => measure_mono fun _ hu => lt_of_le_of_lt h hu

theorem sumTail_zero {σ t : ℝ} (ht : 0 ≤ t) : sumTail σ 0 t = 0 := by
  simp [sumTail, not_lt.2 ht]

/-- Conditioning on the last of the uniform variables. -/
theorem sumTail_succ (σ t : ℝ) (k : ℕ) :
    sumTail σ (k + 1) t = ∫⁻ v : unitInterval, sumTail σ k (t - σ * v) := by
  have hind : iIndepFun (fun (i : ℕ) (u : ℕ → unitInterval) => (u i : ℝ)) uniforms :=
    iIndepFun_infinitePi (P := fun _ : ℕ => (volume : Measure unitInterval))
      (X := fun _ v => (v : ℝ)) fun _ => measurable_subtype_coe
  have hmeas : ∀ i : ℕ, Measurable fun u : ℕ → unitInterval => (u i : ℝ) := fun i =>
    measurable_subtype_coe.comp (measurable_pi_apply i)
  have h1 : IndepFun (fun u : ℕ → unitInterval => ∑ i ∈ Finset.range k, (u i : ℝ))
      (fun u => (u k : ℝ)) uniforms := by
    have := hind.indepFun_finsetSum_of_notMem hmeas (Finset.notMem_range_self (n := k))
    convert this using 1
    ext u
    simp
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map (measurable_partialSum k).aemeasurable
    (hmeas k).aemeasurable).1 h1
  have h3 : uniforms.map (fun u : ℕ → unitInterval => (u k : ℝ)) =
      (volume : Measure unitInterval).map ((↑) : unitInterval → ℝ) := by
    rw [← (measurePreserving_eval_infinitePi (fun _ : ℕ => (volume : Measure unitInterval)) k).map_eq,
      Measure.map_map measurable_subtype_coe (measurable_pi_apply k)]
    rfl
  have hS : MeasurableSet {x : ℝ × ℝ | t < σ * (x.1 + x.2)} :=
    measurableSet_lt measurable_const (by fun_prop)
  have h4 : sumTail σ (k + 1) t =
      uniforms.map (fun u : ℕ → unitInterval => (∑ i ∈ Finset.range k, (u i : ℝ), (u k : ℝ)))
        {x : ℝ × ℝ | t < σ * (x.1 + x.2)} := by
    rw [Measure.map_apply ((measurable_partialSum k).prodMk (hmeas k)) hS]
    simp [sumTail, Finset.sum_range_succ]
  have := (Measure.isProbabilityMeasure_map_iff (μ := uniforms)
    (measurable_partialSum k).aemeasurable).2 inferInstance
  rw [h4, h2, h3, Measure.prod_apply_symm hS,
    lintegral_map (measurable_measure_prodMk_right hS) measurable_subtype_coe]
  refine lintegral_congr fun v => ?_
  rw [Measure.map_apply (measurable_partialSum k) (measurable_prodMk_right hS)]
  refine congrArg _ (Set.ext fun u => ?_)
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, mul_add]
  constructor <;> intro h <;> linarith

theorem waitingLaw_Ioi (σ t : ℝ) :
    waitingLaw σ (Set.Ioi t) = ∑' k : ℕ, ENNReal.ofReal ((1 - σ) * σ ^ k) * sumTail σ k t := by
  rw [waitingLaw, Measure.map_apply (measurable_waitingSum σ) measurableSet_Ioi,
    Measure.prod_apply (measurable_waitingSum σ measurableSet_Ioi), geometricLaw,
    lintegral_sum_measure]
  refine tsum_congr fun k => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rfl

/-- The renewal equation as an identity of extended nonnegative numbers. -/
theorem waitingLaw_Ioi_eq {σ t : ℝ} (hσ : 0 ≤ σ) (ht : 0 ≤ t) :
    waitingLaw σ (Set.Ioi t) =
      ENNReal.ofReal σ * ∫⁻ v : unitInterval, waitingLaw σ (Set.Ioi (t - σ * v)) := by
  have hm : ∀ k : ℕ, Measurable fun v : unitInterval => sumTail σ k (t - σ * v) := fun k =>
    (sumTail_antitone σ k).measurable.comp (by fun_prop)
  simp_rw [waitingLaw_Ioi]
  rw [lintegral_tsum fun k => ((hm k).const_mul _).aemeasurable, ← ENNReal.tsum_mul_left,
    tsum_eq_zero_add' ENNReal.summable, sumTail_zero ht, mul_zero, zero_add]
  refine tsum_congr fun k => ?_
  rw [lintegral_const_mul _ (hm k), ← sumTail_succ, ← mul_assoc, ← ENNReal.ofReal_mul hσ]
  congr 2
  ring

theorem waitTail_antitone {σ : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) : Antitone (waitTail σ) := by
  have := isProbabilityMeasure_waitingLaw hσ
  exact fun _ _ h => measureReal_mono (Set.Ioi_subset_Ioi h)

theorem waitTail_le_one {σ : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) (t : ℝ) : waitTail σ t ≤ 1 := by
  have := isProbabilityMeasure_waitingLaw hσ
  exact measureReal_le_one

theorem waitTail_of_neg {σ : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) {t : ℝ} (ht : t < 0) :
    waitTail σ t = 1 := by
  have := isProbabilityMeasure_geometricLaw hσ
  have h : (fun x : ℕ × (ℕ → unitInterval) =>
      σ * ∑ i ∈ Finset.range x.1, (x.2 i : ℝ)) ⁻¹' Set.Ioi t = Set.univ :=
    Set.eq_univ_of_forall fun x => lt_of_lt_of_le ht
      (mul_nonneg hσ.1 (Finset.sum_nonneg fun i _ => (x.2 i).2.1))
  rw [waitTail, waitingLaw, measureReal_def,
    Measure.map_apply (measurable_waitingSum σ) measurableSet_Ioi, h, measure_univ,
    ENNReal.toReal_one]

theorem waitTail_intervalIntegrable {σ : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) (a b : ℝ) :
    IntervalIntegrable (waitTail σ) volume a b :=
  (waitTail_antitone hσ).intervalIntegrable

/-- The renewal equation of Lemma 1(a). -/
theorem waitTail_renewal {σ : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    waitTail σ t = ∫ v in (t - σ)..t, waitTail σ v := by
  have := isProbabilityMeasure_waitingLaw hσ
  rcases hσ.1.eq_or_lt with h0 | h0
  · subst h0
    have h1 : waitTail 0 t ≤ waitTail 0 0 := waitTail_antitone hσ ht
    rw [waitTail_zero hσ] at h1
    rw [sub_zero, intervalIntegral.integral_same]
    exact le_antisymm h1 (waitTail_nonneg 0 t)
  have hm : Measurable fun v : unitInterval => waitTail σ (t - σ * v) :=
    (waitTail_antitone hσ).measurable.comp (by fun_prop)
  have h1 : waitTail σ t = σ * ∫ v : unitInterval, waitTail σ (t - σ * v) := by
    rw [waitTail, measureReal_def, waitingLaw_Ioi_eq hσ.1 ht, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hσ.1, integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun v => waitTail_nonneg σ _) hm.aestronglyMeasurable]
    congr 3
    funext v
    rw [waitTail, ofReal_measureReal]
  have h2 : ∫ v : unitInterval, waitTail σ (t - σ * v) =
      ∫ v in (0 : ℝ)..1, waitTail σ (t - σ * v) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
    exact unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe
      fun v => waitTail σ (t - σ * v)
  rw [h1, h2, intervalIntegral.integral_comp_sub_mul _ h0.ne', smul_eq_mul, mul_one, mul_zero,
    sub_zero, ← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul]

theorem waitTail_tendsto {σ : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) :
    Tendsto (waitTail σ) atTop (𝓝 0) := by
  have := isProbabilityMeasure_waitingLaw hσ
  have h : ∀ t, waitTail σ t = 1 - cdf (waitingLaw σ) t := fun t => by
    rw [waitTail, cdf_eq_real, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  rw [funext h]
  simpa using (tendsto_cdf_atTop (waitingLaw σ)).const_sub 1

/-- Continuity on `[0, ∞)`, as in Lemma 1(a). -/
theorem waitTail_continuousOn {σ : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) :
    ContinuousOn (waitTail σ) (Set.Ici 0) := by
  have h : Continuous fun t : ℝ => (∫ v in (0 : ℝ)..t, waitTail σ v) -
      ∫ v in (0 : ℝ)..(t - σ), waitTail σ v := by
    have h0 := intervalIntegral.continuous_primitive (waitTail_intervalIntegrable hσ) 0
    exact h0.sub (h0.comp (continuous_sub_right σ))
  refine h.continuousOn.congr fun t ht => ?_
  rw [waitTail_renewal hσ ht]
  exact (intervalIntegral.integral_interval_sub_left (waitTail_intervalIntegrable hσ _ _)
    (waitTail_intervalIntegrable hσ _ _)).symm

/-- Uniqueness for the renewal equation. It replaces the use of Gronwall's lemma in the proof of
Lemma 1(b): the operator is a contraction because `σ < 1`. -/
theorem renewal_unique {σ : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) {d : ℝ → ℝ} {R C : ℝ}
    (hneg : ∀ t < 0, d t = 0) (hbd : ∀ t ≤ R, |d t| ≤ C)
    (heq : ∀ t, 0 ≤ t → t ≤ R → d t = ∫ v in (t - σ)..t, d v) :
    ∀ t ≤ R, d t = 0 := by
  have key : ∀ n : ℕ, ∀ t ≤ R, |d t| ≤ σ ^ n * C := by
    intro n
    induction n with
    | zero => simpa using hbd
    | succ n ih =>
      intro t ht
      rcases lt_or_ge t 0 with h0 | h0
      · rw [hneg t h0, abs_zero]
        exact mul_nonneg (pow_nonneg hσ.1 _) ((abs_nonneg _).trans (hbd t ht))
      · rw [heq t h0 ht, ← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := σ ^ n * C)
          fun v hv => ?_).trans_eq ?_
        · rw [Set.uIoc_of_le (by linarith [hσ.1])] at hv
          exact ih v (hv.2.trans ht)
        · rw [sub_sub_cancel, abs_of_nonneg hσ.1]
          ring
  intro t ht
  have h1 : Tendsto (fun n : ℕ => σ ^ n * C) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hσ.1 hσ.2).mul_const C
  exact abs_eq_zero.1 (le_antisymm (ge_of_tendsto' h1 fun n => key n t ht) (abs_nonneg _))

end AmericanCallSharpCeilingBlackQuotes
