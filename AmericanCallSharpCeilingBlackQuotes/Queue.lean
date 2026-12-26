/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallSharpCeilingBlackQuotes.Renewal
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.LinearCombination

/-!
# The waiting-time law is the stationary law of the queue

One step of the queue turns the distribution function `G` of a law into `t ↦ E exp(-(w + σ - t)^+)`
on `[0, ∞)`. This function satisfies a differential equation, so a law is stationary exactly when `1
- G` satisfies the renewal equation. The written proof quotes this fact as the Pollaczek–Khinchine
formula; here it is proved.
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory

namespace AmericanCallSharpCeilingBlackQuotes

theorem expMeasure_Ici (c : ℝ) :
    expMeasure 1 (Set.Ici c) = ENNReal.ofReal (Real.exp (-max c 0)) := by
  have := isProbabilityMeasure_expMeasure one_pos
  have hn : NullSingletonClass (expMeasure 1) := by
    unfold expMeasure gammaMeasure
    infer_instance
  have h1 : expMeasure 1 (Set.Ici c) = expMeasure 1 (Set.Ioi c) := measure_congr Ioi_ae_eq_Ici.symm
  rw [h1, ← ofReal_measureReal, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
    ← cdf_eq_real, cdf_expMeasure_eq one_pos]
  congr 1
  split_ifs with h
  · rw [max_eq_left h, one_mul]
    ring
  · rw [max_eq_right (not_le.1 h).le]
    simp

/-- The function `E exp(-(w - x)^+)` of `x`, for `w` with law `π`. -/
noncomputable def expShift (π : Measure ℝ) (x : ℝ) : ℝ :=
  ∫ w, Real.exp (-max (w - x) 0) ∂π

theorem exp_neg_max_le_one (y : ℝ) : Real.exp (-max y 0) ≤ 1 :=
  Real.exp_le_one_iff.2 (neg_nonpos.2 (le_max_right _ _))

theorem integrable_exp_neg_max (π : Measure ℝ) [IsProbabilityMeasure π] (x : ℝ) :
    Integrable (fun w => Real.exp (-max (w - x) 0)) π := by
  refine Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
    (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, Real.abs_exp]
  exact exp_neg_max_le_one _

theorem expShift_mono (π : Measure ℝ) [IsProbabilityMeasure π] : Monotone (expShift π) := by
  intro x y hxy
  refine integral_mono (integrable_exp_neg_max π x) (integrable_exp_neg_max π y) fun w => ?_
  exact Real.exp_le_exp.2 (neg_le_neg (max_le_max (by linarith) le_rfl))

theorem expShift_nonneg (π : Measure ℝ) (x : ℝ) : 0 ≤ expShift π x :=
  integral_nonneg fun _ => (Real.exp_pos _).le

theorem expShift_le_one (π : Measure ℝ) [IsProbabilityMeasure π] (x : ℝ) : expShift π x ≤ 1 := by
  refine (integral_mono (integrable_exp_neg_max π x) (integrable_const 1)
    fun w => exp_neg_max_le_one _).trans_eq ?_
  simp

/-- The distribution function after one step of the queue. -/
theorem nextWait_Iic (σ : ℝ) (π : Measure ℝ) [IsProbabilityMeasure π] (t : ℝ) :
    (nextWait σ π).real (Set.Iic t) = if 0 ≤ t then expShift π (t - σ) else 0 := by
  have := isProbabilityMeasure_expMeasure one_pos
  have hm : Measurable fun x : ℝ × ℝ => max (x.1 + σ - x.2) 0 := by fun_prop
  rw [measureReal_def, nextWait, Measure.map_apply hm measurableSet_Iic]
  split_ifs with ht
  · have h1 : (fun x : ℝ × ℝ => max (x.1 + σ - x.2) 0) ⁻¹' Set.Iic t =
        {x : ℝ × ℝ | x.1 - (t - σ) ≤ x.2} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, max_le_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        linarith [h.1]
      · intro h
        exact ⟨by linarith, ht⟩
    rw [h1, Measure.prod_apply (measurableSet_le (by fun_prop) (by fun_prop)), expShift,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le)
        (integrable_exp_neg_max π _).aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun w => expMeasure_Ici (w - (t - σ))
  · have h1 : (fun x : ℝ × ℝ => max (x.1 + σ - x.2) 0) ⁻¹' Set.Iic t = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, max_le_iff, Set.mem_empty_iff_false, iff_false]
      exact fun h => ht h.2
    rw [h1, measure_empty, ENNReal.toReal_zero]

theorem isProbabilityMeasure_nextWait (σ : ℝ) (π : Measure ℝ) [IsProbabilityMeasure π] :
    IsProbabilityMeasure (nextWait σ π) := by
  have := isProbabilityMeasure_expMeasure one_pos
  exact (Measure.isProbabilityMeasure_map_iff
    (by fun_prop : Measurable fun x : ℝ × ℝ => max (x.1 + σ - x.2) 0).aemeasurable).2 inferInstance

theorem integral_exp_neg_max (w a b : ℝ) :
    ∫ x in a..b, (Real.exp (-max (w - x) 0) - (Set.Iic x).indicator (fun _ => (1 : ℝ)) w) =
      Real.exp (-max (w - b) 0) - Real.exp (-max (w - a) 0) := by
  have hind : ∀ x : ℝ, (Set.Iic x).indicator (fun _ => (1 : ℝ)) w =
      (Set.Ici w).indicator (fun _ => (1 : ℝ)) x := fun x => rfl
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right
    (f := fun x => Real.exp (-max (w - x) 0)) (by fun_prop : Continuous _).continuousOn
    (fun x _ => ?_) ?_
  · rcases lt_or_ge x w with h | h
    · rw [Set.indicator_of_notMem (by simpa using h), sub_zero, max_eq_left (by linarith)]
      have h1 : HasDerivAt (fun x => Real.exp (-(w - x))) (Real.exp (-(w - x))) x := by
        have := ((hasDerivAt_id x).const_sub w).neg.exp
        simpa using this
      refine (h1.congr_of_eventuallyEq ?_).hasDerivWithinAt
      filter_upwards [Iio_mem_nhds h] with y hy
      rw [max_eq_left (by linarith [Set.mem_Iio.1 hy])]
    · rw [Set.indicator_of_mem (by simpa using h), max_eq_right (by linarith)]
      simp only [neg_zero, Real.exp_zero, sub_self]
      refine (hasDerivWithinAt_const x (Set.Ioi x) (1 : ℝ)).congr (fun y hy => ?_) ?_
      · rw [max_eq_right (by linarith [Set.mem_Ioi.1 hy]), neg_zero, Real.exp_zero]
      · rw [max_eq_right (by linarith), neg_zero, Real.exp_zero]
  · refine ((by fun_prop : Continuous fun x => Real.exp (-max (w - x) 0)).intervalIntegrable
      a b).sub ?_
    simp_rw [hind]
    have h : Monotone ((Set.Ici w).indicator fun _ => (1 : ℝ)) := by
      intro x y hxy
      by_cases h : w ≤ x
      · rw [Set.indicator_of_mem (by exact h), Set.indicator_of_mem (by exact h.trans hxy)]
      · rw [Set.indicator_of_notMem (by exact h)]
        exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    exact h.intervalIntegrable

/-- The equation `H' = H - G` in integrated form. -/
theorem expShift_sub (π : Measure ℝ) [IsProbabilityMeasure π] (a b : ℝ) :
    expShift π b - expShift π a = ∫ x in a..b, (expShift π x - π.real (Set.Iic x)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) := by
    rw [Set.uIoc]
    infer_instance
  let f : ℝ → ℝ → ℝ := fun x w =>
    Real.exp (-max (w - x) 0) - (Set.Iic x).indicator (fun _ => (1 : ℝ)) w
  have hS : MeasurableSet {z : ℝ × ℝ | z.2 ≤ z.1} := measurableSet_le measurable_snd measurable_fst
  have hf : Integrable (Function.uncurry f) ((volume.restrict (Set.uIoc a b)).prod π) := by
    have h1 : Function.uncurry f = fun z : ℝ × ℝ => Real.exp (-max (z.2 - z.1) 0) -
        {z : ℝ × ℝ | z.2 ≤ z.1}.indicator (fun _ => (1 : ℝ)) z := rfl
    rw [h1]
    refine Integrable.sub ?_ ((integrable_const 1).indicator hS)
    refine Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp]
    exact exp_neg_max_le_one _
  have hswap := intervalIntegral_integral_swap hf
  have h1 : ∀ x, ∫ w, f x w ∂π = expShift π x - π.real (Set.Iic x) := by
    intro x
    simp only [f]
    rw [integral_sub (integrable_exp_neg_max π x)
      ((integrable_const 1).indicator measurableSet_Iic), integral_indicator measurableSet_Iic]
    simp [expShift]
  have h2 : ∀ w, ∫ x in a..b, f x w = Real.exp (-max (w - b) 0) - Real.exp (-max (w - a) 0) :=
    fun w => integral_exp_neg_max w a b
  simp_rw [h1, h2] at hswap
  rw [hswap, integral_sub (integrable_exp_neg_max π b) (integrable_exp_neg_max π a)]
  rfl

theorem monotone_real_Iic (π : Measure ℝ) [IsProbabilityMeasure π] :
    Monotone fun t => π.real (Set.Iic t) :=
  fun _ _ h => measureReal_mono (Set.Iic_subset_Iic.2 h)

theorem waitTail_eq_one_sub {σ : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) (t : ℝ) :
    waitTail σ t = 1 - (waitingLaw σ).real (Set.Iic t) := by
  have := isProbabilityMeasure_waitingLaw hσ
  rw [waitTail, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]

/-- Two probability laws with the same distribution function are equal. -/
theorem eq_of_real_Iic {π ρ : Measure ℝ} [IsProbabilityMeasure π] [IsProbabilityMeasure ρ]
    (h : ∀ t, π.real (Set.Iic t) = ρ.real (Set.Iic t)) : π = ρ := by
  refine Measure.eq_of_cdf π ρ (StieltjesFunction.ext fun t => ?_)
  rw [cdf_eq_real, cdf_eq_real, h]

/-- A stationary law has the tail of `waitingLaw σ`. -/
theorem eq_waitingLaw_of_stationary {σ : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) (π : Measure ℝ)
    [IsProbabilityMeasure π] (hπ : nextWait σ π = π) : π = waitingLaw σ := by
  have hW := isProbabilityMeasure_waitingLaw hσ
  set G : ℝ → ℝ := fun t => π.real (Set.Iic t) with hG
  have hGm : Monotone G := monotone_real_Iic π
  have hGi : ∀ a b, IntervalIntegrable G volume a b := fun a b => hGm.intervalIntegrable
  have hGH : ∀ t, G t = if 0 ≤ t then expShift π (t - σ) else 0 := fun t => by
    rw [← nextWait_Iic σ π t, hπ]
  have hGneg : ∀ t < 0, G t = 0 := fun t ht => by rw [hGH, ite_eq_right (not_le.2 ht)]
  have hGpos : ∀ t, 0 ≤ t → G t = expShift π (t - σ) := fun t ht => by rw [hGH, ite_eq_left ht]
  have hGtop : Tendsto G atTop (𝓝 1) := by
    have := tendsto_cdf_atTop π
    simpa [hG, funext fun t => cdf_eq_real π t] using this
  have hzero : ∫ x in (-σ)..0, G x = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith [hσ.1]), integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => hGneg x hx.2
  -- the integrated equation
  have hren : ∀ t, 0 ≤ t → G t = G 0 + ∫ x in (t - σ)..t, G x := by
    intro t ht
    have h1 := expShift_sub π (-σ) (t - σ)
    have h2 : ∫ x in (-σ)..(t - σ), (expShift π x - G x) =
        ∫ x in (-σ)..(t - σ), (G (x + σ) - G x) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      rw [hGpos (x + σ) (by linarith [hx.1]), add_sub_cancel_right]
    have h3 : ∫ x in (-σ)..(t - σ), G (x + σ) = ∫ x in (0 : ℝ)..t, G x := by
      rw [intervalIntegral.integral_comp_add_right fun x => G x]
      simp
    have h3i : IntervalIntegrable (fun x => G (x + σ)) volume (-σ) (t - σ) :=
      (hGm.comp (fun _ _ h => by simpa using h)).intervalIntegrable
    have h4 := hGpos t ht
    have h5 := hGpos 0 le_rfl
    rw [zero_sub] at h5
    have h6 := intervalIntegral.integral_interval_sub_left (hGi 0 t) (hGi 0 (t - σ))
    have h7 := intervalIntegral.integral_add_adjacent_intervals (hGi (-σ) 0) (hGi 0 (t - σ))
    have h8 : ∫ x in (-σ)..(t - σ), (expShift π x - π.real (Set.Iic x)) =
        ∫ x in (-σ)..(t - σ), (expShift π x - G x) := rfl
    rw [h8, h2, intervalIntegral.integral_sub h3i (hGi _ _), h3] at h1
    linarith
  -- the limit `t → ∞` gives the mass at zero
  have hG0 : G 0 = 1 - σ := by
    have h1 : Tendsto (fun t => ∫ x in (t - σ)..t, G x) atTop (𝓝 σ) := by
      have hlow : Tendsto (fun t => σ * G (t - σ)) atTop (𝓝 σ) := by
        simpa [sub_eq_add_neg] using
          (hGtop.comp (tendsto_atTop_add_const_right _ (-σ) tendsto_id)).const_mul σ
      have hup : Tendsto (fun t => σ * G t) atTop (𝓝 σ) := by simpa using hGtop.const_mul σ
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun t => ?_) fun t => ?_
      · have := intervalIntegral.integral_mono_on (a := t - σ) (b := t) (by linarith [hσ.1])
          intervalIntegrable_const (hGi _ _) fun x hx => hGm hx.1
        simpa using this
      · have := intervalIntegral.integral_mono_on (a := t - σ) (b := t) (by linarith [hσ.1])
          (hGi _ _) intervalIntegrable_const fun x hx => hGm hx.2
        simpa using this
    have h2 : Tendsto G atTop (𝓝 (G 0 + σ)) :=
      (h1.const_add (G 0)).congr' (by
        filter_upwards [eventually_ge_atTop 0] with t ht
        exact (hren t ht).symm)
    linarith [tendsto_nhds_unique hGtop h2]
  refine eq_of_real_Iic fun t => ?_
  have h := renewal_unique hσ (d := fun s => (1 - G s) - waitTail σ s) (R := t) (C := 2)
    (fun s hs => by simp only [hGneg s hs, waitTail_of_neg hσ hs]; ring)
    (fun s _ => by
      have h1 : 0 ≤ G s := measureReal_nonneg
      have h2 : G s ≤ 1 := measureReal_le_one
      have h3 := waitTail_nonneg σ s
      have h4 := waitTail_le_one hσ s
      rw [abs_le]
      constructor <;> linarith)
    (fun s hs _ => by
      rw [intervalIntegral.integral_sub (intervalIntegrable_const.sub (hGi _ _))
        (waitTail_intervalIntegrable hσ _ _), ← waitTail_renewal hσ hs,
        intervalIntegral.integral_sub intervalIntegrable_const (hGi _ _)]
      have := hren s hs
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      linarith) t le_rfl
  have h2 := waitTail_eq_one_sub hσ t
  simp only [hG] at h
  linarith

theorem integral_sub_waitTail_aux {σ : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    ∫ v in (t - σ)..t, (1 - waitTail σ v) = σ - waitTail σ t := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const (waitTail_intervalIntegrable hσ _ _),
    ← waitTail_renewal hσ ht]
  simp

/-- `waitingLaw σ` is stationary. The defect `D(t) = G(t) - E exp(-(w + σ - t)^+)` satisfies `D' =
D` and is bounded, so it vanishes. -/
theorem nextWait_waitingLaw {σ : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) :
    nextWait σ (waitingLaw σ) = waitingLaw σ := by
  have hW := isProbabilityMeasure_waitingLaw hσ
  have hN := isProbabilityMeasure_nextWait σ (waitingLaw σ)
  set π := waitingLaw σ with hπ
  set G : ℝ → ℝ := fun t => π.real (Set.Iic t) with hG
  have hGw : ∀ t, G t = 1 - waitTail σ t := fun t => by
    rw [waitTail_eq_one_sub hσ]
    ring
  have hGm : Monotone G := monotone_real_Iic π
  have hGi : ∀ a b, IntervalIntegrable G volume a b := fun a b => hGm.intervalIntegrable
  have hGneg : ∀ t < 0, G t = 0 := fun t ht => by rw [hGw, waitTail_of_neg hσ ht, sub_self]
  have hzero : ∫ x in (-σ)..0, G x = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith [hσ.1]), integral_Ioc_eq_integral_Ioo]
    exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => hGneg x hx.2
  have hren : ∀ t, 0 ≤ t → G t = (1 - σ) + ∫ x in (t - σ)..t, G x := by
    intro t ht
    rw [intervalIntegral.integral_congr (g := fun x => 1 - waitTail σ x) fun x _ => hGw x,
      integral_sub_waitTail_aux hσ ht, hGw]
    ring
  have hHm := expShift_mono π
  have hHi : ∀ a b, IntervalIntegrable (fun x => expShift π (x - σ)) volume a b := fun a b =>
    (hHm.comp (fun _ _ h => by simpa using h)).intervalIntegrable
  set D : ℝ → ℝ := fun t => G t - expShift π (t - σ) with hD
  have hDi : ∀ a b, IntervalIntegrable D volume a b := fun a b => (hGi a b).sub (hHi a b)
  have hDeq : ∀ t, 0 ≤ t → D t = D 0 + ∫ x in (0 : ℝ)..t, D x := by
    intro t ht
    have h1 := expShift_sub π (-σ) (t - σ)
    have h8 : ∫ x in (-σ)..(t - σ), (expShift π x - π.real (Set.Iic x)) =
        (∫ x in (-σ)..(t - σ), expShift π x) - ∫ x in (-σ)..(t - σ), G x :=
      intervalIntegral.integral_sub hHm.intervalIntegrable (hGi _ _)
    have h3 : ∫ x in (0 : ℝ)..t, expShift π (x - σ) = ∫ x in (-σ)..(t - σ), expShift π x := by
      rw [intervalIntegral.integral_comp_sub_right fun x => expShift π x]
      simp
    have h4 : ∫ x in (0 : ℝ)..t, D x =
        (∫ x in (0 : ℝ)..t, G x) - ∫ x in (0 : ℝ)..t, expShift π (x - σ) :=
      intervalIntegral.integral_sub (hGi _ _) (hHi _ _)
    have h6 := intervalIntegral.integral_interval_sub_left (hGi 0 t) (hGi 0 (t - σ))
    have h7 := intervalIntegral.integral_add_adjacent_intervals (hGi (-σ) 0) (hGi 0 (t - σ))
    have h9 := hren t ht
    have h10 := hren 0 le_rfl
    rw [zero_sub, hzero] at h10
    simp only [hD, zero_sub] at h4 ⊢
    rw [h4, h3]
    linarith
  have hDbd : ∀ t, |D t| ≤ 1 := by
    intro t
    have h1 : 0 ≤ G t := measureReal_nonneg
    have h2 : G t ≤ 1 := measureReal_le_one
    have h3 := expShift_nonneg π (t - σ)
    have h4 := expShift_le_one π (t - σ)
    rw [abs_le]
    constructor <;> simp only [hD] <;> linarith
  have hprim : Continuous fun t => ∫ x in (0 : ℝ)..t, D x := intervalIntegral.continuous_primitive hDi 0
  have hconst : ∀ t, 0 < t → D t = Real.exp t * D 0 := by
    intro t ht
    obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope
      (fun s => Real.exp (-s) * (D 0 + ∫ x in (0 : ℝ)..s, D x)) (fun _ => 0) ht
      (by fun_prop) (fun s hs => by
        have hcont : ContinuousAt D s := by
          have h1 : ContinuousAt (fun s => D 0 + ∫ x in (0 : ℝ)..s, D x) s := by fun_prop
          refine h1.congr ?_
          filter_upwards [Ioi_mem_nhds hs.1] with u hu
          exact (hDeq u (le_of_lt hu)).symm
        have h1 : HasDerivAt (fun s => ∫ x in (0 : ℝ)..s, D x) (D s) s :=
          intervalIntegral.integral_hasDerivAt_right (hDi 0 s)
            ((hGm.measurable.sub (hHm.measurable.comp (measurable_id.sub_const σ))
              ).stronglyMeasurable.stronglyMeasurableAtFilter) hcont
        have h2 := ((hasDerivAt_neg s).exp).mul (h1.const_add (D 0))
        refine h2.congr_deriv ?_
        rw [← hDeq s hs.1.le]
        ring)
    rw [eq_comm, div_eq_zero_iff] at h
    rcases h with h | h
    · rw [← hDeq t ht.le, intervalIntegral.integral_same, neg_zero, Real.exp_zero, one_mul,
        add_zero, sub_eq_zero] at h
      rw [← h, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    · linarith
  have hD0 : D 0 = 0 := by
    by_contra hne
    have h1 : Tendsto (fun t => Real.exp t * |D 0|) atTop atTop :=
      Real.tendsto_exp_atTop.atTop_mul_const (abs_pos.2 hne)
    obtain ⟨t, ht1, ht2⟩ := ((h1.eventually_gt_atTop 1).and (eventually_gt_atTop 0)).exists
    have h2 := hDbd t
    rw [hconst t ht2, abs_mul, Real.abs_exp] at h2
    linarith
  refine eq_of_real_Iic fun t => ?_
  rw [nextWait_Iic]
  split_ifs with ht
  · have h : D t = 0 := by
      rcases ht.eq_or_lt with h | h
      · rw [← h, hD0]
      · rw [hconst t h, hD0, mul_zero]
    simp only [hD, hG] at h
    linarith
  · exact (hGneg t (not_le.1 ht)).symm

/-- **Pollaczek–Khinchine formula for the M/D/1 queue.** For arrival rate `1` and service time
`0 ≤ σ < 1`, `waitingLaw σ` is a probability law, and it is the only stationary law of the waiting
time: a probability law `π` is reproduced by one step of the queue exactly when it is
`waitingLaw σ`. -/
theorem waitingLaw_unique_stationary (σ : ℝ) (hσ : σ ∈ Set.Ico (0 : ℝ) 1) :
    IsProbabilityMeasure (waitingLaw σ) ∧
      ∀ π : Measure ℝ, IsProbabilityMeasure π → (nextWait σ π = π ↔ π = waitingLaw σ) :=
  ⟨isProbabilityMeasure_waitingLaw hσ, fun π _ =>
    ⟨eq_waitingLaw_of_stationary hσ π, fun h => h ▸ nextWait_waitingLaw hσ⟩⟩

end AmericanCallSharpCeilingBlackQuotes
