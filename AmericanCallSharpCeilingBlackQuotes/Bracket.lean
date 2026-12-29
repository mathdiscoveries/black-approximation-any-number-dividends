/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallSharpCeilingBlackQuotes.Constant
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The elementary bracket and the asymptotic size of the constant

The exponential bounds `e^{-θ(t+σ)} < P(W_σ > t) < e^{-θt}` for `0 < σ < 1` and `t ≥ 0`, where
`θ > 0` solves `e^{θσ} = 1 + θ` (Lemma 1(c) of the written proof), and Theorem 2(2) and 2(3), which
follow from them.
-/

@[expose] public section

open MeasureTheory Filter Topology Asymptotics

namespace AmericanCallSharpCeilingBlackQuotes

/-- The positivity argument at the end of the proof of Lemma 1(c). -/
theorem renewal_pos {σ : ℝ} (hσ : 0 < σ) {d : ℝ → ℝ} (hi : ∀ a b, IntervalIntegrable d volume a b)
    (hc : ContinuousOn d (Set.Ici 0)) (hneg : ∀ t ∈ Set.Ioo (-σ) 0, 0 < d t)
    (heq : ∀ t, 0 ≤ t → d t = ∫ v in (t - σ)..t, d v) : ∀ t, 0 ≤ t → 0 < d t := by
  intro t ht
  by_contra hcon
  have hcomp : IsCompact (Set.Icc 0 t ∩ d ⁻¹' Set.Iic 0) :=
    isCompact_Icc.of_isClosed_subset ((hc.mono Set.Icc_subset_Ici_self).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic) Set.inter_subset_left
  obtain ⟨t₁, ⟨⟨h0, h1⟩, h2⟩, hmin⟩ := hcomp.exists_isLeast ⟨t, ⟨ht, le_rfl⟩, not_lt.1 hcon⟩
  have h3 : 0 < ∫ v in (t₁ - σ)..t₁, d v := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hi _ _) (fun s hs => ?_) (by linarith)
    rcases lt_or_ge s 0 with h | h
    · exact hneg s ⟨by linarith [hs.1], h⟩
    · by_contra h4
      exact absurd (hmin ⟨⟨h, hs.2.le.trans h1⟩, not_lt.1 h4⟩) (not_le.2 hs.2)
  rw [← heq t₁ h0] at h3
  exact absurd h2 (not_le.2 h3)

/-- Exponentials with the right rate solve the renewal equation. -/
theorem integral_exp_renewal {σ θ : ℝ} (hθ : 0 < θ) (h : Real.exp (θ * σ) = 1 + θ) (c t : ℝ) :
    ∫ v in (t - σ)..t, Real.exp (-θ * (v + c)) = Real.exp (-θ * (t + c)) := by
  have hd : ∀ v ∈ Set.uIcc (t - σ) t,
      HasDerivAt (fun v => -Real.exp (-θ * (v + c)) / θ) (Real.exp (-θ * (v + c))) v := by
    intro v _
    have h1 := ((((hasDerivAt_id v).add_const c).const_mul (-θ)).exp.neg).div_const θ
    refine h1.congr_deriv ?_
    simp only [id]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun v => Real.exp (-θ * (v + c))).intervalIntegrable _ _)]
  have h2 : Real.exp (-θ * (t - σ + c)) = Real.exp (-θ * (t + c)) * (1 + θ) := by
    rw [← h, ← Real.exp_add]
    ring_nf
  rw [h2]
  field_simp
  ring

/-- Lemma 1(c), upper bound. -/
theorem waitTail_lt_exp {σ θ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hθ : 0 < θ)
    (h : Real.exp (θ * σ) = 1 + θ) {t : ℝ} (ht : 0 ≤ t) : waitTail σ t < Real.exp (-θ * t) := by
  have hσ' : σ ∈ Set.Ico (0 : ℝ) 1 := ⟨hσ.1.le, hσ.2⟩
  have hE : Continuous fun v => Real.exp (-θ * (v + 0)) := by fun_prop
  have := renewal_pos hσ.1 (d := fun v => Real.exp (-θ * (v + 0)) - waitTail σ v)
    (fun a b => (hE.intervalIntegrable a b).sub (waitTail_intervalIntegrable hσ' a b))
    (hE.continuousOn.sub (waitTail_continuousOn hσ'))
    (fun v hv => by
      rw [waitTail_of_neg hσ' hv.2, sub_pos, Real.one_lt_exp_iff]
      nlinarith [hv.2])
    (fun v hv => by
      rw [intervalIntegral.integral_sub (hE.intervalIntegrable _ _)
        (waitTail_intervalIntegrable hσ' _ _), integral_exp_renewal hθ h,
        ← waitTail_renewal hσ' hv]) t ht
  simpa using this

/-- Lemma 1(c), lower bound. -/
theorem exp_lt_waitTail {σ θ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hθ : 0 < θ)
    (h : Real.exp (θ * σ) = 1 + θ) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-θ * (t + σ)) < waitTail σ t := by
  have hσ' : σ ∈ Set.Ico (0 : ℝ) 1 := ⟨hσ.1.le, hσ.2⟩
  have hE : Continuous fun v => Real.exp (-θ * (v + σ)) := by fun_prop
  have := renewal_pos hσ.1 (d := fun v => waitTail σ v - Real.exp (-θ * (v + σ)))
    (fun a b => (waitTail_intervalIntegrable hσ' a b).sub (hE.intervalIntegrable a b))
    ((waitTail_continuousOn hσ').sub hE.continuousOn)
    (fun v hv => by
      rw [waitTail_of_neg hσ' hv.2, sub_pos, Real.exp_lt_one_iff]
      nlinarith [hv.1])
    (fun v hv => by
      rw [intervalIntegral.integral_sub (waitTail_intervalIntegrable hσ' _ _)
        (hE.intervalIntegrable _ _), integral_exp_renewal hθ h,
        ← waitTail_renewal hσ' hv]) t ht
  linarith

/-- The rate of Lemma 1(c) exists. -/
theorem exists_rate {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ θ, 0 < θ ∧ Real.exp (θ * σ) = 1 + θ := by
  have h0 := hσ.1
  have h1 : 0 < 1 - σ := by linarith [hσ.2]
  have hc : ContinuousOn (fun θ : ℝ => Real.exp (θ * σ) - (1 + θ))
      (Set.Icc ((1 - σ) / 2) (2 / σ ^ 2)) := by fun_prop
  have hle : (1 - σ) / 2 ≤ 2 / σ ^ 2 := by
    rw [div_le_div_iff₀ two_pos (by positivity)]
    nlinarith [mul_pos h0 h0, mul_pos h0 h1]
  have hlo : Real.exp ((1 - σ) / 2 * σ) - (1 + (1 - σ) / 2) ≤ 0 := by
    have h2 : 0 < 1 - (1 - σ) / 2 * σ := by nlinarith
    have h3 := Real.one_sub_le_exp_neg ((1 - σ) / 2 * σ)
    have h4 : Real.exp ((1 - σ) / 2 * σ) * (1 - (1 - σ) / 2 * σ) ≤ 1 := by
      calc _ ≤ Real.exp ((1 - σ) / 2 * σ) * Real.exp (-((1 - σ) / 2 * σ)) :=
            mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h5 : 1 ≤ (1 + (1 - σ) / 2) * (1 - (1 - σ) / 2 * σ) := by nlinarith [mul_pos h1 h1]
    linarith [le_of_mul_le_mul_right (h4.trans h5) h2]
  have hhi : 0 ≤ Real.exp (2 / σ ^ 2 * σ) - (1 + 2 / σ ^ 2) := by
    have h2 := Real.quadratic_le_exp_of_nonneg (x := 2 / σ ^ 2 * σ) (by positivity)
    have h3 : (2 / σ ^ 2 * σ) ^ 2 / 2 = 2 / σ ^ 2 := by
      field_simp
    have h4 : 0 < 2 / σ ^ 2 * σ := by positivity
    linarith
  obtain ⟨θ, hθ, h⟩ := intermediate_value_Icc hle hc ⟨hlo, hhi⟩
  refine ⟨θ, by linarith [hθ.1], ?_⟩
  have h : Real.exp (θ * σ) - (1 + θ) = 0 := h
  linarith

/-- The upper bound in (5.1). -/
theorem waitQuantile_lt {σ θ p : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hθ : 0 < θ)
    (h : Real.exp (θ * σ) = 1 + θ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    waitQuantile σ p < Real.log (1 / p) / θ := by
  have hσ' : σ ∈ Set.Ico (0 : ℝ) 1 := ⟨hσ.1.le, hσ.2⟩
  have hL : 0 < Real.log (1 / p) := Real.log_pos ((one_lt_div hp.1).2 hp.2)
  have hτ : 0 < Real.log (1 / p) / θ := div_pos hL hθ
  rcases lt_or_ge p σ with hpσ | hpσ
  · have h1 := waitTail_lt_exp hσ hθ h hτ.le
    have h2 : Real.exp (-θ * (Real.log (1 / p) / θ)) = p := by
      rw [neg_mul, mul_div_cancel₀ _ hθ.ne', one_div, Real.log_inv, neg_neg, Real.exp_log hp.1]
    rw [h2] at h1
    refine lt_of_le_of_ne ((waitQuantile_le_iff hσ' ⟨hp.1, hp.2.le⟩ hτ.le).2 h1.le) fun heq => ?_
    rw [← heq, waitTail_waitQuantile hσ' hp.1 hpσ] at h1
    exact lt_irrefl _ h1
  · rwa [waitQuantile_eq_zero hσ' hpσ]

/-- The lower bound in (5.1). -/
theorem lt_waitQuantile {σ θ p : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hθ : 0 < θ)
    (h : Real.exp (θ * σ) = 1 + θ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Real.log (1 / p) / θ - σ < waitQuantile σ p := by
  have h1 := (waitQuantile_isLeast σ p ⟨hσ.1.le, hσ.2⟩ ⟨hp.1, hp.2.le⟩).1
  have h2 := (exp_lt_waitTail hσ hθ h h1.1).trans_le h1.2
  rw [← Real.lt_log_iff_exp_lt hp.1] at h2
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hθ, one_div, Real.log_inv]
  linarith

/-- `ρ - 1 - ln ρ` is strictly decreasing on `(0, 1)`. -/
theorem sub_log_strictAnti {ρ ρ' : ℝ} (h0 : 0 < ρ) (h : ρ < ρ') (h1 : ρ' < 1) :
    ρ' - 1 - Real.log ρ' < ρ - 1 - Real.log ρ := by
  have h0' : 0 < ρ' := h0.trans h
  have h2 := Real.log_le_sub_one_of_pos (div_pos h0 h0')
  rw [Real.log_div h0.ne' h0'.ne'] at h2
  have h3 : ρ / ρ' < 1 := (div_lt_one h0').2 h
  have h4 : ρ' * (ρ / ρ') = ρ := mul_div_cancel₀ _ h0'.ne'
  nlinarith

/-- The root `ρ` of Theorem 2(2). -/
theorem exists_root {η : ℝ} (hη : 0 < η) :
    ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ρ - 1 - Real.log ρ = η := by
  have h0 := Real.exp_pos (-(1 + η))
  have h1 : Real.exp (-(1 + η)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hc : ContinuousOn (fun ρ : ℝ => ρ - 1 - Real.log ρ) (Set.Icc (Real.exp (-(1 + η))) 1) :=
    (by fun_prop : Continuous fun ρ : ℝ => ρ - 1).continuousOn.sub
      (Real.continuousOn_log.mono fun x hx => (h0.trans_le hx.1).ne')
  obtain ⟨ρ, hρ, h⟩ := intermediate_value_Icc' h1 hc (show η ∈ Set.Icc _ _ from
    ⟨by simpa using hη.le, by rw [Real.log_exp]; linarith⟩)
  have h : ρ - 1 - Real.log ρ = η := h
  refine ⟨ρ, ⟨h0.trans_le hρ.1, lt_of_le_of_ne hρ.2 fun h2 => ?_⟩, h⟩
  rw [h2, Real.log_one] at h
  linarith

/-- The upper bound in Theorem 2(2), at the service time with `1 + θ = 1/ρ`. -/
theorem exists_bracket_lt_root {a p ρ : ℝ} (ha : 0 < a) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (h : ρ - 1 - Real.log ρ = Real.log (1 / p) / a) :
    ∃ σ ∈ Set.Ico (0 : ℝ) 1, bracket a p σ < a * (1 - ρ) := by
  have hρ0 := hρ.1
  have hlog : Real.log ρ < 0 := Real.log_neg hρ.1 hρ.2
  set θ := 1 / ρ - 1 with hθ
  have hθ0 : 0 < θ := by
    have := (one_lt_div hρ.1).2 hρ.2
    linarith
  have hθρ : θ * ρ = 1 - ρ := by
    rw [hθ]
    field_simp
  set σ := -Real.log ρ / θ with hσ
  have hσθ : θ * σ = -Real.log ρ := mul_div_cancel₀ _ hθ0.ne'
  have hσ0 : 0 < σ := div_pos (by linarith) hθ0
  have hσ1 : σ < 1 := by
    rw [hσ, div_lt_one hθ0, ← Real.log_inv, ← one_div]
    have h1 := Real.log_lt_sub_one_of_pos (one_div_pos.2 hρ.1) (by
      rw [ne_eq, div_eq_one_iff_eq hρ0.ne']
      exact hρ.2.ne')
    exact h1
  have hexp : Real.exp (θ * σ) = 1 + θ := by
    rw [hσθ, Real.exp_neg, Real.exp_log hρ0, hθ]
    ring
  refine ⟨σ, ⟨hσ0.le, hσ1⟩, ?_⟩
  have h1 := waitQuantile_lt ⟨hσ0, hσ1⟩ hθ0 hexp hp
  have h2 : Real.log (1 / p) = a * (ρ - 1 - Real.log ρ) := by
    rw [h, mul_div_cancel₀ _ ha.ne']
  have h3 : a * (1 - σ) + Real.log (1 / p) / θ = a * (1 - ρ) := by
    have h4 : (ρ - 1) / θ = -ρ := by
      rw [div_eq_iff hθ0.ne']
      linarith
    calc a * (1 - σ) + Real.log (1 / p) / θ = a * (1 + (ρ - 1) / θ) := by
          rw [h2, hσ]
          ring
      _ = a * (1 - ρ) := by
          rw [h4]
          ring
  unfold bracket
  linarith

/-- The lower bound in Theorem 2(2). The tangent inequality for `ln` replaces the discussion of the
function `g`. -/
theorem lt_bracket_of_root {a p ρ σ : ℝ} (ha : 0 < a) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (h : ρ - 1 - Real.log ρ = Real.log (1 / p) / a)
    (hσ : σ ∈ Set.Ico (0 : ℝ) 1) : a * (1 - ρ) - 1 < bracket a p σ := by
  rcases hσ.1.eq_or_lt with h0 | h0
  · have h1 := waitQuantile_nonneg σ p
    have h2 := mul_pos ha hρ.1
    unfold bracket
    rw [← h0] at h1 ⊢
    linarith
  · obtain ⟨θ, hθ, hexp⟩ := exists_rate ⟨h0, hσ.2⟩
    have h1 := lt_waitQuantile ⟨h0, hσ.2⟩ hθ hexp hp
    have h2 : Real.log (1 / p) = a * (ρ - 1 - Real.log ρ) := by
      rw [h, mul_div_cancel₀ _ ha.ne']
    have h3 : θ * σ = Real.log (1 + θ) := by rw [← hexp, Real.log_exp]
    have h4 := Real.log_le_sub_one_of_pos (mul_pos hρ.1 (by linarith : 0 < 1 + θ))
    rw [Real.log_mul hρ.1.ne' (by linarith), ← h3] at h4
    have h5 : θ * (a * (1 - ρ)) ≤ θ * (a * (1 - σ) + Real.log (1 / p) / θ) := by
      rw [mul_add, mul_div_cancel₀ _ hθ.ne', h2]
      nlinarith [mul_le_mul_of_nonneg_left h4 ha.le]
    have h6 := le_of_mul_le_mul_left h5 hθ
    unfold bracket
    linarith [hσ.2]

/-- **Theorem 2(2).** For `S > K`, with `a = (K - Δ)/(S - K)` and `p = 1 - Δ/K`, the equation
`ρ - 1 - ln ρ = ln(1/p)/a` has exactly one root `ρ` in `(0, 1)`, and `G - 1 < M < G` for
`G = 1 + a (1 - ρ)`. -/
theorem sharpConst_bracket (K S Δ : ℝ) (hΔ : 0 < Δ) (hΔK : Δ < K) (hS : K < S) :
    ∃ ρ : ℝ, (ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
        ρ - 1 - Real.log ρ = Real.log (1 / (1 - Δ / K)) / ((K - Δ) / (S - K))) ∧
      (∀ ρ' ∈ Set.Ioo (0 : ℝ) 1,
        ρ' - 1 - Real.log ρ' = Real.log (1 / (1 - Δ / K)) / ((K - Δ) / (S - K)) → ρ' = ρ) ∧
      (1 + (K - Δ) / (S - K) * (1 - ρ)) - 1 < sharpConst K S Δ ∧
      sharpConst K S Δ < 1 + (K - Δ) / (S - K) * (1 - ρ) := by
  have ha := slope_pos hΔK hS
  have hp := ratio_mem hΔ hΔK
  have hη : 0 < Real.log (1 / (1 - Δ / K)) / ((K - Δ) / (S - K)) :=
    div_pos (Real.log_pos ((one_lt_div hp.1).2 hp.2)) ha
  obtain ⟨ρ, hρ, h⟩ := exists_root hη
  refine ⟨ρ, ⟨hρ, h⟩, fun ρ' hρ' h' => ?_, ?_, ?_⟩
  · rcases lt_trichotomy ρ' ρ with h1 | h1 | h1
    · have := sub_log_strictAnti hρ'.1 h1 hρ.2
      linarith
    · exact h1
    · have := sub_log_strictAnti hρ.1 h1 hρ'.2
      linarith
  · obtain ⟨σ, hσ, h1⟩ := (sharpConst_isLeast K S Δ hΔ hΔK hS).1
    have h2 : (K - Δ) / (S - K) * (1 - ρ) - 1 < sharpBracket K S Δ σ :=
      lt_bracket_of_root ha hp hρ h hσ
    linarith
  · obtain ⟨σ, hσ, h1⟩ := exists_bracket_lt_root ha hp hρ h
    exact (sharpConst_le hΔK hS hσ).trans_lt (add_lt_add_right (show sharpBracket K S Δ σ < _ from h1) 1)

/-- The expansion of `ρ` in the proof of Theorem 2(3), with explicit constants: for `δ = 1 - ρ` and
`η = -δ - ln(1 - δ)`. -/
theorem sqrt_bounds {ρ η : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (h : ρ - 1 - Real.log ρ = η) :
    1 - ρ ≤ Real.sqrt (2 * η) ∧ Real.sqrt (2 * η) ≤ 1 - ρ + η := by
  have hρ0 := hρ.1
  have hδ : 0 < 1 - ρ := by linarith [hρ.2]
  have h1 : (1 - ρ) + (1 - ρ) ^ 2 / 2 ≤ -Real.log ρ := by
    have hs := Real.hasSum_pow_div_log_of_abs_lt_one (x := 1 - ρ) (by
      rw [abs_of_pos hδ]
      linarith)
    have h2 := sum_le_hasSum (Finset.range 2) (fun i _ => by positivity) hs
    rw [Finset.sum_range_succ, Finset.sum_range_one, sub_sub_cancel] at h2
    norm_num at h2 ⊢
    linarith
  have h2 : -Real.log ρ ≤ (1 / ρ - ρ) / 2 := by
    have h3 := Real.self_le_sinh_iff.2 (neg_nonneg.2 (Real.log_nonpos hρ0.le hρ.2.le))
    rw [Real.sinh_eq, neg_neg, Real.exp_neg, Real.exp_log hρ0] at h3
    rwa [one_div]
  have h3 : (1 - ρ) ^ 2 ≤ 2 * η := by linarith
  have hη : 0 ≤ η := by nlinarith
  refine ⟨Real.le_sqrt_of_sq_le h3, Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩⟩
  have h4 : ρ * (1 / ρ) = 1 := mul_one_div_cancel hρ0.ne'
  have h5 : ρ * -Real.log ρ ≤ ρ * ((1 / ρ - ρ) / 2) := mul_le_mul_of_nonneg_left h2 hρ0.le
  have h6 : 2 * η * ρ ≤ (1 - ρ) ^ 2 := by
    rw [← h]
    linarith
  nlinarith [sq_nonneg η]

/-- **Theorem 2(3).** For fixed `K` and `Δ`, as `S` decreases to `K`,
`M = √(2 (K - Δ) ln(K/(K - Δ)) / (S - K)) + O(1)`. -/
theorem sharpConst_asymptotic (K Δ : ℝ) (hΔ : 0 < Δ) (hΔK : Δ < K) :
    (fun S : ℝ => sharpConst K S Δ -
        Real.sqrt (2 * (K - Δ) * Real.log (K / (K - Δ)) / (S - K)))
      =O[𝓝[>] K] fun _ => (1 : ℝ) := by
  have hK : 0 < K := hΔ.trans hΔK
  have hp := ratio_mem hΔ hΔK
  have hinv : 1 / (1 - Δ / K) = K / (K - Δ) := by
    have : K - Δ ≠ 0 := by linarith
    have h2 : 1 - Δ / K ≠ 0 := hp.1.ne'
    field_simp
  have hL : 0 < Real.log (K / (K - Δ)) := by
    rw [← hinv]
    exact Real.log_pos ((one_lt_div hp.1).2 hp.2)
  refine IsBigO.of_bound (1 + Real.log (K / (K - Δ))) ?_
  filter_upwards [self_mem_nhdsWithin] with S hS
  obtain ⟨ρ, ⟨hρ, h⟩, -, h1, h2⟩ := sharpConst_bracket K S Δ hΔ hΔK hS
  have ha := slope_pos hΔK hS
  rw [hinv] at h
  set a := (K - Δ) / (S - K) with ha'
  set L := Real.log (K / (K - Δ)) with hL'
  obtain ⟨h3, h4⟩ := sqrt_bounds hρ h
  have h5 : Real.sqrt (2 * (K - Δ) * L / (S - K)) = a * Real.sqrt (2 * (L / a)) := by
    have h6 : 2 * (K - Δ) * L / (S - K) = a ^ 2 * (2 * (L / a)) := by
      have : S - K ≠ 0 := by linarith [Set.mem_Ioi.1 hS]
      have h8 : 2 * (K - Δ) * L / (S - K) = 2 * a * L := by
        rw [ha']
        ring
      rw [h8]
      field_simp
    rw [h6, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le]
  rw [h5, norm_one, mul_one, Real.norm_eq_abs, abs_le]
  have h7 : a * (L / a) = L := mul_div_cancel₀ _ ha.ne'
  have h8 := mul_le_mul_of_nonneg_left h3 ha.le
  have h9 := mul_le_mul_of_nonneg_left h4 ha.le
  constructor <;> linarith

end AmericanCallSharpCeilingBlackQuotes
