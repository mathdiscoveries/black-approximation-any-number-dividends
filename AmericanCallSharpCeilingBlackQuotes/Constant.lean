/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallSharpCeilingBlackQuotes.Area
public import AmericanCallSharpCeilingBlackQuotes.Erlang
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# The constant: attained minimum and logarithmic closed form

The main tool is the bound `P(W_σ ≤ t) ≤ (1 - σ) e^t` for `t ≥ 0`, with equality for
`0 ≤ t ≤ σ`. It gives `q_σ(p) ≥ ln((1 - p)/(1 - σ))`, hence `M ≥ 2 + ln λ` always, with equality in
the range of Theorem 2(1). This replaces the convexity argument of the written proof.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace AmericanCallSharpCeilingBlackQuotes

/-! ## Growth of the distribution function -/

theorem one_sub_waitTail_step {σ : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) {u t : ℝ} (hu : 0 ≤ u)
    (hut : u ≤ t) :
    (1 - (t - u)) * (1 - waitTail σ t) ≤ 1 - waitTail σ u := by
  have hI := waitTail_intervalIntegrable hσ
  have h1 := waitTail_renewal hσ hu
  have h2 := waitTail_renewal hσ (hu.trans hut)
  have h3 := intervalIntegral.integral_interval_sub_left (hI 0 t) (hI 0 (t - σ))
  have h4 := intervalIntegral.integral_interval_sub_left (hI 0 u) (hI 0 (u - σ))
  have h5 := intervalIntegral.integral_interval_sub_left (hI 0 t) (hI 0 u)
  have h6 := intervalIntegral.integral_interval_sub_left (hI 0 (t - σ)) (hI 0 (u - σ))
  have h7 : (t - u) * waitTail σ t ≤ ∫ v in u..t, waitTail σ v := by
    have := intervalIntegral.integral_mono_on hut intervalIntegrable_const (hI u t)
      fun v hv => waitTail_antitone hσ hv.2
    simpa using this
  have h8 : ∫ v in (u - σ)..(t - σ), waitTail σ v ≤ t - u := by
    have := intervalIntegral.integral_mono_on (a := u - σ) (b := t - σ) (by linarith) (hI _ _)
      intervalIntegrable_const fun v _ => waitTail_le_one hσ v
    simpa using this
  linarith

/-- The distribution function grows at most like `e^t`. -/
theorem one_sub_waitTail_le_exp {σ : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) {u t : ℝ} (hu : 0 ≤ u)
    (hut : u ≤ t) :
    1 - waitTail σ t ≤ Real.exp (t - u) * (1 - waitTail σ u) := by
  set x := t - u with hx
  have hx0 : 0 ≤ x := by linarith
  have key : ∀ n : ℕ, x < n → (1 + -x / n) ^ n * (1 - waitTail σ t) ≤ 1 - waitTail σ u := by
    intro n hn
    have hn0 : (0 : ℝ) < n := hx0.trans_lt hn
    have hfac : 0 ≤ 1 + -x / n := by
      have : x / n ≤ 1 := (div_le_one hn0).2 hn.le
      rw [neg_div]
      linarith
    have hj : ∀ j : ℕ, (1 + -x / n) ^ j * (1 - waitTail σ (u + j * (x / n))) ≤ 1 - waitTail σ u := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have hxn : 0 ≤ x / n := div_nonneg hx0 hn0.le
        have hstep := one_sub_waitTail_step hσ (u := u + j * (x / n))
          (t := u + (j + 1 : ℕ) * (x / n)) (by positivity) (by push_cast; linarith)
        have he : 1 - (u + (j + 1 : ℕ) * (x / n) - (u + j * (x / n))) = 1 + -x / n := by
          push_cast
          ring
        rw [he] at hstep
        calc (1 + -x / n) ^ (j + 1) * (1 - waitTail σ (u + (j + 1 : ℕ) * (x / n)))
            = (1 + -x / n) ^ j * ((1 + -x / n) *
                (1 - waitTail σ (u + (j + 1 : ℕ) * (x / n)))) := by ring
          _ ≤ (1 + -x / n) ^ j * (1 - waitTail σ (u + j * (x / n))) :=
              mul_le_mul_of_nonneg_left hstep (pow_nonneg hfac j)
          _ ≤ _ := ih
    have h1 := hj n
    rwa [mul_div_cancel₀ _ hn0.ne', hx, add_sub_cancel] at h1
  have hlim := (Real.tendsto_one_add_div_pow_exp (-x)).mul_const (1 - waitTail σ t)
  have h1 : Real.exp (-x) * (1 - waitTail σ t) ≤ 1 - waitTail σ u := by
    refine le_of_tendsto hlim ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop x] with n hn
    exact key n hn
  calc 1 - waitTail σ t = Real.exp x * (Real.exp (-x) * (1 - waitTail σ t)) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le

theorem one_sub_waitTail_le {σ : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    1 - waitTail σ t ≤ (1 - σ) * Real.exp t := by
  have h := one_sub_waitTail_le_exp hσ le_rfl ht
  rw [waitTail_zero hσ, sub_zero] at h
  linarith

/-- The explicit value on `[0, σ]` in Lemma 1(b). -/
theorem waitTail_eq_of_le {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) (htσ : t ≤ σ) :
    waitTail σ t = 1 - (1 - σ) * Real.exp t := by
  rw [waitTail_eq_erlangSum hσ (N := 2) ht (by push_cast; linarith [hσ.1]), erlangSum,
    Finset.sum_range_succ, Finset.sum_range_one]
  have h1 : erlangCut 1 (t - (1 : ℕ) * σ) = 0 := by
    unfold erlangCut
    split_ifs with h
    · have : t - (1 : ℕ) * σ = 0 := by
        push_cast at h ⊢
        linarith
      rw [this]
      simp [erlangTerm]
    · rfl
  rw [h1]
  simp [erlangCut, ht, erlangTerm]

/-- The explicit value on `[σ, 2σ]`. -/
theorem waitTail_eq_of_le_two {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) {t : ℝ} (ht : σ ≤ t)
    (htσ : t ≤ 2 * σ) :
    waitTail σ t = 1 - (1 - σ) * (Real.exp t - (t - σ) * Real.exp (t - σ)) := by
  have ht0 : 0 ≤ t := hσ.1.le.trans ht
  rw [waitTail_eq_erlangSum hσ (N := 3) ht0 (by push_cast; linarith [hσ.1]), erlangSum,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h2 : erlangCut 2 (t - (2 : ℕ) * σ) = 0 := by
    unfold erlangCut
    split_ifs with h
    · have : t - (2 : ℕ) * σ = 0 := by
        push_cast at h ⊢
        linarith
      rw [this]
      simp [erlangTerm]
    · rfl
  rw [h2]
  simp only [erlangCut, erlangTerm, Nat.cast_zero, zero_mul, sub_zero, ht0, ite_true, Nat.cast_one,
    one_mul, sub_nonneg.2 ht, pow_zero, pow_one, Nat.factorial, div_one, mul_one, add_zero]
  ring

/-! ## The quantile -/

/-- A lower bound for the quantile, which also shows that it tends to `∞` as `σ → 1`. It replaces
Lemma 4(c). -/
theorem log_le_waitQuantile {σ p : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Real.log ((1 - p) / (1 - σ)) ≤ waitQuantile σ p := by
  have h1 := (waitQuantile_isLeast σ p hσ ⟨hp.1, hp.2.le⟩).1
  have h2 := one_sub_waitTail_le hσ h1.1
  have h3 : 0 < 1 - σ := by linarith [hσ.2]
  rw [Real.log_le_iff_le_exp (div_pos (by linarith [hp.2]) h3), div_le_iff₀ h3]
  linarith [h1.2]

/-- Continuity of the tail in the service time. -/
theorem continuousAt_waitTail {σ c : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hc : 0 ≤ c) :
    ContinuousAt (fun s => waitTail s c) σ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (c / (σ / 2))
  rw [div_lt_iff₀ (by linarith [hσ.1])] at hN
  have hcut : ∀ k : ℕ, Continuous fun s : ℝ => erlangCut k (c - k * s) := by
    intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Nat.cast_zero, zero_mul, sub_zero]
      exact continuous_const
    · have : Continuous (erlangCut k) := by
        refine Continuous.if_le (erlangTerm_continuous k) continuous_const continuous_const
          continuous_id fun x hx => ?_
        rw [← show (0 : ℝ) = x from hx]
        simp [erlangTerm, hk.ne']
      exact this.comp (by fun_prop)
  have h1 : Continuous fun s => 1 - (1 - s) * erlangSum s N c := by
    unfold erlangSum
    fun_prop
  refine h1.continuousAt.congr ?_
  filter_upwards [Ioo_mem_nhds (show σ / 2 < σ by linarith [hσ.1]) hσ.2] with s hs
  refine (waitTail_eq_erlangSum ⟨by linarith [hs.1, hσ.1], hs.2⟩ hc (hN.trans_le ?_)).symm
  exact mul_le_mul_of_nonneg_left hs.1.le (Nat.cast_nonneg N)

/-! ## The bracket -/

/-- The function `a (1 - σ) + q_σ(p)` that is minimised, for arbitrary `a` and `p`. -/
noncomputable def bracket (a p σ : ℝ) : ℝ :=
  a * (1 - σ) + waitQuantile σ p

theorem bracket_bddBelow {a : ℝ} (ha : 0 ≤ a) (p : ℝ) : BddBelow (bracket a p '' Set.Ico 0 1) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩
  exact add_nonneg (mul_nonneg ha (by linarith [hσ.2])) (waitQuantile_nonneg σ p)

theorem lowerSemicontinuousOn_bracket (a : ℝ) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    LowerSemicontinuousOn (bracket a p) (Set.Ico 0 1) := by
  intro σ hσ y hy
  have hlin : Continuous fun s : ℝ => a * (1 - s) := by fun_prop
  rcases lt_or_ge y (a * (1 - σ)) with h | h
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (hlin.continuousAt.eventually (lt_mem_nhds h))]
      with s hs
    exact lt_add_of_lt_of_nonneg hs (waitQuantile_nonneg s p)
  · have hy' : y - a * (1 - σ) < waitQuantile σ p := by
      unfold bracket at hy
      linarith
    obtain ⟨c, hc1, hc2⟩ := exists_between hy'
    have hc0 : 0 ≤ c := by linarith
    have hpσ : p < σ := by
      by_contra hcon
      rw [waitQuantile_eq_zero hσ (not_lt.1 hcon)] at hc2
      linarith
    have hσ' : σ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.1.trans hpσ, hσ.2⟩
    have hp' : p ∈ Set.Ioc (0 : ℝ) 1 := ⟨hp.1, hp.2.le⟩
    have h1 : p < waitTail σ c := not_le.1 fun h' =>
      absurd ((waitQuantile_le_iff hσ hp' hc0).2 h') (not_le.2 hc2)
    have h2 : y - c < a * (1 - σ) := by linarith
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((continuousAt_waitTail hσ' hc0).eventually (lt_mem_nhds h1)),
      mem_nhdsWithin_of_mem_nhds (hlin.continuousAt.eventually (lt_mem_nhds h2))] with s hs hs1 hs2
    have h3 : c < waitQuantile s p := not_le.1 fun h' =>
      absurd ((waitQuantile_le_iff hs hp' hc0).1 h') (not_le.2 hs1)
    unfold bracket
    linarith

/-- The minimum is attained. Lower semicontinuity replaces the joint continuity of Lemma 4(b). -/
theorem exists_bracket_min {a p : ℝ} (ha : 0 < a) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ σ ∈ Set.Ico (0 : ℝ) 1, ∀ σ' ∈ Set.Ico (0 : ℝ) 1, bracket a p σ ≤ bracket a p σ' := by
  set σ₁ := 1 - (1 - p) * Real.exp (-a) with hσ₁
  have hq : 0 < 1 - p := by linarith [hp.2]
  have hE : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hE0 := Real.exp_pos (-a)
  have h0 : 0 ≤ σ₁ := by
    have := mul_le_mul_of_nonneg_left hE hq.le
    linarith [hp.1]
  have h1 : σ₁ < 1 := by
    have := mul_pos hq hE0
    linarith
  obtain ⟨σ, hσ, hmin⟩ := (lowerSemicontinuousOn_bracket a hp).mono
    (fun x (hx : x ∈ Set.Icc 0 σ₁) => ⟨hx.1, hx.2.trans_lt h1⟩) |>.exists_isMinOn
      (Set.nonempty_Icc.2 h0) isCompact_Icc
  refine ⟨σ, ⟨hσ.1, hσ.2.trans_lt h1⟩, fun σ' hσ' => ?_⟩
  rcases le_or_gt σ' σ₁ with h | h
  · exact hmin ⟨hσ'.1, h⟩
  · have h2 : bracket a p σ ≤ bracket a p 0 := hmin ⟨le_rfl, h0⟩
    have h3 : bracket a p 0 = a := by
      rw [bracket, waitQuantile_eq_zero (by norm_num) hp.1.le]
      ring
    have h4 : a ≤ waitQuantile σ' p := by
      refine le_trans ?_ (log_le_waitQuantile hσ' hp)
      have h5 : 0 < 1 - σ' := by linarith [hσ'.2]
      rw [Real.le_log_iff_exp_le (div_pos hq h5), le_div_iff₀ h5]
      have h6 : 1 - σ' ≤ (1 - p) * Real.exp (-a) := by linarith
      calc Real.exp a * (1 - σ') ≤ Real.exp a * ((1 - p) * Real.exp (-a)) :=
            mul_le_mul_of_nonneg_left h6 (Real.exp_pos a).le
        _ = 1 - p := by
            rw [mul_comm (1 - p), ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
              one_mul]
    have h7 : 0 ≤ a * (1 - σ') := mul_nonneg ha.le (by linarith [hσ'.2])
    rw [h3] at h2
    exact h2.trans (h4.trans (le_add_of_nonneg_left h7))

/-- The bound behind `2 + ln λ`, for every service time. -/
theorem one_add_log_le_bracket {a p σ : ℝ} (ha : 0 < a) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hσ : σ ∈ Set.Ico (0 : ℝ) 1) : 1 + Real.log (a * (1 - p)) ≤ bracket a p σ := by
  have h1 := log_le_waitQuantile hσ hp
  have hs : 0 < 1 - σ := by linarith [hσ.2]
  have hq : 0 < 1 - p := by linarith [hp.2]
  have h2 := Real.log_le_sub_one_of_pos (mul_pos ha hs)
  rw [Real.log_mul ha.ne' hs.ne'] at h2
  rw [Real.log_div hq.ne' hs.ne'] at h1
  rw [Real.log_mul ha.ne' hq.ne', bracket]
  linarith

/-- An upper bound for the quantile at small times, from the explicit value on `[0, σ]`. -/
theorem waitQuantile_le_of_le {σ p t : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (ht : 0 ≤ t) (htσ : t ≤ σ) (h : 1 - p ≤ (1 - σ) * Real.exp t) : waitQuantile σ p ≤ t := by
  refine (waitQuantile_le_iff ⟨hσ.1.le, hσ.2⟩ ⟨hp.1, hp.2.le⟩ ht).2 ?_
  rw [waitTail_eq_of_le hσ ht htσ]
  linarith

/-- The case of small `λ`: the bracket is at least `λ`. -/
theorem lam_le_bracket {a p σ : ℝ} (ha : 0 < a) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hσ : σ ∈ Set.Ico (0 : ℝ) 1) (hl : a * (1 - p) ≤ 1) : a * (1 - p) ≤ bracket a p σ := by
  have hs : 0 < 1 - σ := by linarith [hσ.2]
  have hq : 0 < 1 - p := by linarith [hp.2]
  have h0 := waitQuantile_nonneg σ p
  rcases le_or_gt σ p with h | h
  · have := mul_le_mul_of_nonneg_left (show 1 - p ≤ 1 - σ by linarith) ha.le
    unfold bracket
    linarith
  · have h1 := log_le_waitQuantile hσ hp
    have h2 := Real.log_le_sub_one_of_pos (div_pos hs hq)
    have h3 : Real.log ((1 - p) / (1 - σ)) = -Real.log ((1 - σ) / (1 - p)) := by
      rw [← Real.log_inv, inv_div]
    -- the remaining inequality is linear in `1 - σ`
    have h4 : (1 - a * (1 - p)) * ((1 - σ) / (1 - p)) ≤ (1 - a * (1 - p)) * 1 :=
      mul_le_mul_of_nonneg_left ((div_le_one hq).2 (by linarith)) (by linarith)
    have h5 : a * (1 - p) * ((1 - σ) / (1 - p)) = a * (1 - σ) := by field_simp
    unfold bracket
    nlinarith

/-- If `λ > 1`, some value of the bracket is below `λ`, its value at `σ = p`. So no minimiser lies
in `[0, p]`, where the bracket is at least `λ`. -/
theorem exists_bracket_lt {a p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hl : 1 < a * (1 - p)) :
    ∃ σ ∈ Set.Ico (0 : ℝ) 1, bracket a p σ < a * (1 - p) := by
  have hq : 0 < 1 - p := by linarith [hp.2]
  obtain ⟨t, ht0, ht⟩ := exists_between (lt_min (sub_pos.2 hl) hp.1)
  have ht1 : 1 + t < a * (1 - p) := by linarith [ht.trans_le (min_le_left _ _)]
  have ht2 : t < p := ht.trans_le (min_le_right _ _)
  have hE1 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hE0 := Real.exp_pos (-t)
  have hE2 : (1 + t) * Real.exp (-t) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) hE0.le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    linarith
  have h1 : (1 - p) * Real.exp (-t) < 1 - p := by nlinarith
  have h2 : 0 < (1 - p) * Real.exp (-t) := mul_pos hq hE0
  refine ⟨1 - (1 - p) * Real.exp (-t), ⟨by linarith [hp.1], by linarith⟩, ?_⟩
  have h3 : waitQuantile (1 - (1 - p) * Real.exp (-t)) p ≤ t := by
    refine waitQuantile_le_of_le ⟨by linarith [hp.1], by linarith⟩ hp ht0.le (by linarith) ?_
    rw [sub_sub_cancel, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have h4 : t < a * (1 - p) * (1 - Real.exp (-t)) := by
    have h5 : t * Real.exp (-t) ≤ 1 - Real.exp (-t) := by linarith
    have h6 : 0 < 1 - Real.exp (-t) := by linarith
    have h7 : (1 + t) * (1 - Real.exp (-t)) < a * (1 - p) * (1 - Real.exp (-t)) :=
      mul_lt_mul_of_pos_right ht1 h6
    linarith
  unfold bracket
  rw [sub_sub_cancel]
  linarith

/-! ## The constant -/

section

variable {K S Δ : ℝ}

theorem ratio_mem (hΔ : 0 < Δ) (hΔK : Δ < K) : 1 - Δ / K ∈ Set.Ioo (0 : ℝ) 1 := by
  have hK : 0 < K := hΔ.trans hΔK
  have h1 : 0 < Δ / K := div_pos hΔ hK
  have h2 : Δ / K < 1 := (div_lt_one hK).2 hΔK
  exact ⟨by linarith, by linarith⟩

theorem slope_pos (hΔK : Δ < K) (hS : K < S) : 0 < (K - Δ) / (S - K) :=
  div_pos (by linarith) (by linarith)

theorem lam_eq (hK : K ≠ 0) (hS : K < S) :
    lam K S Δ = (K - Δ) / (S - K) * (1 - (1 - Δ / K)) := by
  have : S - K ≠ 0 := by linarith
  unfold lam
  field_simp
  ring

/-- The minimum over `0 ≤ σ < 1` that defines the constant `M` is attained, for `S > K`. -/
theorem sharpConst_isLeast (K S Δ : ℝ) (hΔ : 0 < Δ) (hΔK : Δ < K) (hS : K < S) :
    IsLeast (sharpBracket K S Δ '' Set.Ico 0 1) (sharpConst K S Δ - 1) := by
  obtain ⟨σ, hσ, hmin⟩ := exists_bracket_min (slope_pos hΔK hS) (ratio_mem hΔ hΔK)
  have h : IsLeast (sharpBracket K S Δ '' Set.Ico 0 1) (sharpBracket K S Δ σ) := by
    refine ⟨⟨σ, hσ, rfl⟩, ?_⟩
    rintro _ ⟨σ', hσ', rfl⟩
    exact hmin σ' hσ'
  rw [sharpConst, h.csInf_eq, add_sub_cancel_left]
  exact h

theorem sharpConst_le (hΔK : Δ < K) (hS : K < S) {σ : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) :
    sharpConst K S Δ ≤ 1 + sharpBracket K S Δ σ :=
  add_le_add le_rfl (csInf_le (bracket_bddBelow (slope_pos hΔK hS).le _) ⟨σ, hσ, rfl⟩)

theorem le_sharpConst {c : ℝ} (h : ∀ σ ∈ Set.Ico (0 : ℝ) 1, c ≤ sharpBracket K S Δ σ) :
    1 + c ≤ sharpConst K S Δ := by
  refine add_le_add le_rfl (le_csInf ⟨_, 0, by norm_num, rfl⟩ ?_)
  rintro _ ⟨σ, hσ, rfl⟩
  exact h σ hσ

/-- **Theorem 2(1).** For `S > K`, if `λ ≥ 1` and `ln λ ≤ 1 - 1/a = 1 - (S - K)/(K - Δ)`, then
`M = 2 + ln λ`. -/
theorem sharpConst_eq_two_add_log (K S Δ : ℝ) (hΔ : 0 < Δ) (hΔK : Δ < K) (hS : K < S)
    (h1 : 1 ≤ lam K S Δ) (h2 : Real.log (lam K S Δ) ≤ 1 - (S - K) / (K - Δ)) :
    sharpConst K S Δ = 2 + Real.log (lam K S Δ) := by
  have hK : 0 < K := hΔ.trans hΔK
  have ha := slope_pos hΔK hS
  have hp := ratio_mem hΔ hΔK
  have hl := lam_eq (Δ := Δ) hK.ne' hS
  have hinv : (S - K) / (K - Δ) = ((K - Δ) / (S - K))⁻¹ := (inv_div _ _).symm
  set a := (K - Δ) / (S - K) with ha'
  set p := 1 - Δ / K with hp'
  rw [hinv] at h2
  rw [hl] at h1 h2 ⊢
  refine le_antisymm ?_ ?_
  · have h3 : 0 ≤ Real.log (a * (1 - p)) := Real.log_nonneg h1
    have ha1 : 1 < a := by nlinarith [hp.1, hp.2]
    have hinv1 : 0 < a⁻¹ ∧ a⁻¹ < 1 := ⟨inv_pos.2 ha, inv_lt_one_of_one_lt₀ ha1⟩
    have h4 := sharpConst_le hΔK hS (Δ := Δ) (σ := 1 - a⁻¹) ⟨by linarith, by linarith⟩
    have h5 : waitQuantile (1 - a⁻¹) p ≤ Real.log (a * (1 - p)) := by
      refine waitQuantile_le_of_le ⟨by linarith, by linarith⟩ hp h3 h2 ?_
      rw [Real.exp_log (by linarith), sub_sub_cancel (1 : ℝ) a⁻¹, ← mul_assoc, inv_mul_cancel₀ ha.ne',
        one_mul]
    have h6 : sharpBracket K S Δ (1 - a⁻¹) = 1 + waitQuantile (1 - a⁻¹) p := by
      rw [sharpBracket, ← ha', ← hp', sub_sub_cancel, mul_inv_cancel₀ ha.ne']
    linarith
  · have := le_sharpConst (K := K) (S := S) (Δ := Δ) fun σ hσ => one_add_log_le_bracket ha hp hσ
    linarith

/-- The value of the constant for `λ ≤ 1`, in Theorem 1(4). -/
theorem sharpConst_eq_one_add_lam (hΔ : 0 < Δ) (hΔK : Δ < K) (hS : K < S) (h1 : lam K S Δ ≤ 1) :
    sharpConst K S Δ = 1 + lam K S Δ := by
  have hK : 0 < K := hΔ.trans hΔK
  have ha := slope_pos hΔK hS
  have hp := ratio_mem hΔ hΔK
  rw [lam_eq (Δ := Δ) hK.ne' hS] at h1 ⊢
  refine le_antisymm ?_ (le_sharpConst fun σ hσ => lam_le_bracket ha hp hσ h1)
  refine (sharpConst_le hΔK hS (σ := 1 - Δ / K) ⟨hp.1.le, hp.2⟩).trans_eq ?_
  rw [sharpBracket, waitQuantile_eq_zero ⟨hp.1.le, hp.2⟩ le_rfl, add_zero]

end

end AmericanCallSharpCeilingBlackQuotes
