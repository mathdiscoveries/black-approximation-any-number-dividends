/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallSharpCeilingBlackQuotes.Worst
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.NormNum.NatFactorial

/-!
# The printed numbers

The values for strike `100` and total dividend `10`. The value at `S = 102` needs a lower bound for
the bracket at every service time. For `0 ≤ t ≤ σ` this is the bound `P(W_σ ≤ t) ≤ (1 - σ) e^t`, for
`σ ≤ t ≤ 2σ` the explicit formula with two terms, and for later times the growth bound from `2σ` on.
-/

@[expose] public section

open MeasureTheory

namespace AmericanCallSharpCeilingBlackQuotes

/-! ## Elementary bounds for the exponential function -/

/-- An upper Taylor bound on the negative axis, used for the next lemma. -/
theorem exp_le_quadratic {x : ℝ} (hx : x ≤ 0) : Real.exp x ≤ 1 + x + x ^ 2 / 2 := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y => Real.exp y - (1 + y + y ^ 2 / 2))
      (Real.exp y - (1 + y)) y := by
    intro y
    have h1 := (Real.hasDerivAt_exp y).sub
      (((hasDerivAt_id y).const_add 1).add (((hasDerivAt_id y).pow 2).div_const 2))
    refine h1.congr_deriv ?_
    simp only [id]
    norm_num
  have hm : Monotone fun y => Real.exp y - (1 + y + y ^ 2 / 2) :=
    monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt) fun y => by
      rw [(hd y).deriv]
      linarith [Real.add_one_le_exp y]
  have h := hm hx
  simp only [Real.exp_zero] at h
  norm_num at h
  linarith

/-- The cubic Taylor polynomial is a lower bound on the negative axis, where the partial sums do not
bound the exponential function term by term. -/
theorem cubic_le_exp {x : ℝ} (hx : x ≤ 0) : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have hd : ∀ y : ℝ, HasDerivAt (fun y => Real.exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6))
      (Real.exp y - (1 + y + y ^ 2 / 2)) y := by
    intro y
    have h1 := (Real.hasDerivAt_exp y).sub
      ((((hasDerivAt_id y).const_add 1).add (((hasDerivAt_id y).pow 2).div_const 2)).add
        (((hasDerivAt_id y).pow 3).div_const 6))
    refine h1.congr_deriv ?_
    simp only [id]
    norm_num
    ring
  have hm : AntitoneOn (fun y => Real.exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6)) (Set.Iic 0) :=
    antitoneOn_of_deriv_nonpos (convex_Iic 0) (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => by
        rw [interior_Iic] at hy
        rw [(hd y).deriv]
        linarith [exp_le_quadratic (le_of_lt hy)]
  have h := hm (Set.mem_Iic.2 hx) (Set.mem_Iic.2 le_rfl) hx
  simp only [Real.exp_zero] at h
  norm_num at h
  linarith

theorem cubic_le_exp' (x : ℝ) : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  rcases le_total x 0 with h | h
  · exact cubic_le_exp h
  · have := Real.sum_le_exp_of_nonneg h 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
    norm_num at this
    linarith

/-- Taylor bounds in a form ready for rational arithmetic. -/
theorem exp_taylor_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 100 := by
  have := Real.exp_bound' h0 h1 (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
  norm_num at this
  linarith

theorem taylor_le_exp {x : ℝ} (h0 : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have := Real.sum_le_exp_of_nonneg h0 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
  norm_num at this
  linarith

/-! ## The constant at `S = 102` -/

/-- The value `e^{1.05188955}`, from above. -/
theorem exp_time_le : Real.exp (2.67824355 - 45 * 0.0361412) ≤ 2.8630559 := by
  have e : (2.67824355 - 45 * 0.0361412 : ℝ) = 1 + 0.05188955 := by norm_num
  rw [e, Real.exp_add]
  have h1 := exp_taylor_le (x := 0.05188955) (by norm_num) (by norm_num)
  have h2 := Real.exp_one_lt_d9
  calc Real.exp 1 * Real.exp 0.05188955 ≤ 2.7182818286 *
        (1 + 0.05188955 + 0.05188955 ^ 2 / 2 + 0.05188955 ^ 3 / 6 + 0.05188955 ^ 4 / 24 +
          0.05188955 ^ 5 / 100) := mul_le_mul h2.le h1 (Real.exp_pos _).le (by norm_num)
    _ ≤ 2.8630559 := by norm_num

/-- The value `e^{0.0361412 - 1}`, from below. -/
theorem le_exp_shift : (0.3814182 : ℝ) ≤ Real.exp (0.0361412 - 1) := by
  rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos 1)]
  have h1 := taylor_le_exp (x := 0.0361412) (by norm_num)
  have h2 := Real.exp_one_lt_d9
  calc (0.3814182 : ℝ) * Real.exp 1 ≤ 0.3814182 * 2.7182818286 :=
        mul_le_mul_of_nonneg_left h2.le (by norm_num)
    _ ≤ 1 + 0.0361412 + 0.0361412 ^ 2 / 2 + 0.0361412 ^ 3 / 6 + 0.0361412 ^ 4 / 24 := by norm_num
    _ ≤ _ := h1

/-- The bound for `σ ≤ t ≤ 2σ`, where the minimum lies. With `u = s - 0.0361412`, the exponential in
the price direction is bounded by its cubic Taylor polynomial and the other one by its tangent. -/
theorem middle_bound {s : ℝ} (h1 : 0.0157 ≤ s) (h2 : s ≤ 0.0382) (hd0 : 0 ≤ 1.67824355 - 44 * s) :
    s * Real.exp (2.67824355 - 45 * s) * (1 - (1.67824355 - 44 * s) * Real.exp (s - 1)) < 0.1 := by
  obtain ⟨u, rfl⟩ : ∃ u, s = 0.0361412 + u := ⟨s - 0.0361412, by ring⟩
  have hA : 0.3814182 * (1 + u) ≤ Real.exp (0.0361412 + u - 1) := by
    have e : (0.0361412 + u - 1 : ℝ) = (0.0361412 - 1) + u := by ring
    rw [e, Real.exp_add]
    exact mul_le_mul le_exp_shift (by linarith [Real.add_one_le_exp u]) (by linarith)
      (Real.exp_pos _).le
  have hE : Real.exp (2.67824355 - 45 * (0.0361412 + u)) * Real.exp (45 * u) ≤ 2.8630559 := by
    rw [← Real.exp_add]
    refine le_trans (le_of_eq ?_) exp_time_le
    congr 1
    ring
  have hP := cubic_le_exp' (45 * u)
  have hs : 0 < 0.0361412 + u := by linarith
  set X := 1 - (1.67824355 - 44 * (0.0361412 + u)) * Real.exp (0.0361412 + u - 1) with hX
  set X' := 1 - (1.67824355 - 44 * (0.0361412 + u)) * (0.3814182 * (1 + u)) with hX'
  have hXX : X ≤ X' := sub_le_sub_left (mul_le_mul_of_nonneg_left hA hd0) 1
  have hX0 : 0 ≤ X' := by
    rw [hX']
    nlinarith
  have hE0 := Real.exp_pos (45 * u)
  have key : (0.0361412 + u) * 2.8630559 * X' <
      0.1 * (1 + 45 * u + (45 * u) ^ 2 / 2 + (45 * u) ^ 3 / 6) := by
    rw [hX']
    nlinarith [mul_nonneg (sq_nonneg u) (show (0 : ℝ) ≤ u + 0.0205 by linarith),
      sq_nonneg (u + 0.00000008), sq_nonneg u]
  have h3 : (0.0361412 + u) * Real.exp (2.67824355 - 45 * (0.0361412 + u)) * X * Real.exp (45 * u) <
      0.1 * Real.exp (45 * u) := by
    calc _ ≤ (0.0361412 + u) * Real.exp (2.67824355 - 45 * (0.0361412 + u)) * X' *
          Real.exp (45 * u) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXX ?_) hE0.le
          exact mul_nonneg hs.le (Real.exp_pos _).le
      _ = (0.0361412 + u) * X' *
          (Real.exp (2.67824355 - 45 * (0.0361412 + u)) * Real.exp (45 * u)) := by ring
      _ ≤ (0.0361412 + u) * X' * 2.8630559 :=
          mul_le_mul_of_nonneg_left hE (mul_nonneg hs.le hX0)
      _ = (0.0361412 + u) * 2.8630559 * X' := by ring
      _ < _ := key
      _ ≤ _ := mul_le_mul_of_nonneg_left hP (by norm_num)
  exact lt_of_mul_lt_mul_right h3 hE0.le

/-- The bound for `t ≤ σ`. -/
theorem early_bound {s : ℝ} (h : 1.67824355 / 44 ≤ s) :
    s * Real.exp (2.67824355 - 45 * s) < 0.1 := by
  set s₁ : ℝ := 1.67824355 / 44 with hs₁
  have hs₁0 : 0 < s₁ := by
    rw [hs₁]
    norm_num
  have h1 : s ≤ s₁ * Real.exp (45 * (s - s₁)) := by
    have h2 := Real.add_one_le_exp (45 * (s - s₁))
    have h3 : s ≤ s₁ * (45 * (s - s₁) + 1) := by
      have h4 : 0 ≤ (45 * s₁ - 1) * (s - s₁) :=
        mul_nonneg (by rw [hs₁]; norm_num) (by linarith)
      linarith
    exact h3.trans (mul_le_mul_of_nonneg_left h2 hs₁0.le)
  have h5 : s * Real.exp (2.67824355 - 45 * s) ≤ s₁ * Real.exp (1 - s₁) := by
    calc _ ≤ s₁ * Real.exp (45 * (s - s₁)) * Real.exp (2.67824355 - 45 * s) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = s₁ * Real.exp (1 - s₁) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          rw [hs₁]
          ring
  refine h5.trans_lt ?_
  have h6 := exp_le_quadratic (x := -s₁) (by linarith)
  have h7 : Real.exp (1 - s₁) ≤ 2.7182818286 * (1 + -s₁ + (-s₁) ^ 2 / 2) := by
    rw [sub_eq_add_neg, Real.exp_add]
    exact mul_le_mul Real.exp_one_lt_d9.le h6 (Real.exp_pos _).le (by norm_num)
  refine (mul_le_mul_of_nonneg_left h7 hs₁0.le).trans_lt ?_
  rw [hs₁]
  norm_num

/-- The bound for `t > 2σ`. -/
theorem late_bound {s : ℝ} (h0 : 0 < s) (h : s ≤ 0.0158) :
    s * Real.exp (2.67824355 - 45 * s) * (1 - (1 - s) * Real.exp (-(1 - s))) < 0.1 := by
  have h1 : s * Real.exp (2.67824355 - 45 * s) ≤ 0.12 := by
    have h2 := Real.add_one_le_exp (45 * s - 1)
    have h3 : 45 * s * Real.exp (-(45 * s)) ≤ Real.exp (-1) := by
      calc 45 * s * Real.exp (-(45 * s)) ≤ Real.exp (45 * s - 1) * Real.exp (-(45 * s)) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ = Real.exp (-1) := by
            rw [← Real.exp_add]
            congr 1
            ring
    have h4 : 45 * (s * Real.exp (2.67824355 - 45 * s)) ≤ Real.exp 1 * Real.exp 0.67824355 := by
      calc 45 * (s * Real.exp (2.67824355 - 45 * s)) =
            45 * s * Real.exp (-(45 * s)) * Real.exp 2.67824355 := by
            rw [mul_assoc (45 * s), ← Real.exp_add]
            ring_nf
        _ ≤ Real.exp (-1) * Real.exp 2.67824355 :=
            mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
        _ = _ := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            norm_num
    have h5 := exp_taylor_le (x := 0.67824355) (by norm_num) (by norm_num)
    have h6 : Real.exp 1 * Real.exp 0.67824355 ≤ 2.7182818286 *
        (1 + 0.67824355 + 0.67824355 ^ 2 / 2 + 0.67824355 ^ 3 / 6 + 0.67824355 ^ 4 / 24 +
          0.67824355 ^ 5 / 100) :=
      mul_le_mul Real.exp_one_lt_d9.le h5 (Real.exp_pos _).le (by norm_num)
    norm_num at h6
    linarith
  have h7 : (0.36 : ℝ) ≤ Real.exp (-(1 - s)) := by
    have h8 : Real.exp (-1) ≤ Real.exp (-(1 - s)) := Real.exp_le_exp.2 (by linarith)
    refine le_trans ?_ h8
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
    refine Real.exp_one_lt_d9.le.trans ?_
    norm_num
  have h9 : (0.35 : ℝ) ≤ (1 - s) * Real.exp (-(1 - s)) := by nlinarith
  have h10 := mul_pos h0 (Real.exp_pos (2.67824355 - 45 * s))
  nlinarith

/-- The lower bound for the bracket at `S = 102`. -/
theorem le_bracket_102 {σ : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) : 2.67824355 ≤ bracket 45 0.9 σ := by
  by_contra hcon
  rw [not_le, bracket] at hcon
  have hp : (0.9 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := by norm_num
  have hq0 := waitQuantile_nonneg σ 0.9
  set t := 2.67824355 - 45 * (1 - σ) with ht
  have ht0 : 0 < t := by linarith
  have hv : 0.1 ≤ 1 - waitTail σ t := by
    have := (waitQuantile_le_iff hσ hp ht0.le).1 (by linarith)
    linarith
  have hs0 : 0 < 1 - σ := by linarith [hσ.2]
  have hσ0 : 0 < σ := by
    rw [ht] at ht0
    linarith
  have hσ' : σ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hσ0, hσ.2⟩
  rcases le_or_gt t σ with h1 | h1
  · have h2 := early_bound (s := 1 - σ) (by rw [div_le_iff₀ (by norm_num)]; linarith)
    rw [← ht] at h2
    linarith [one_sub_waitTail_le hσ ht0.le]
  · rcases le_or_gt t (2 * σ) with h2 | h2
    · have h3 := middle_bound (s := 1 - σ) (by linarith) (by linarith) (by linarith)
      rw [← ht] at h3
      have h4 : Real.exp (t - σ) = Real.exp t * Real.exp (1 - σ - 1) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h5 : t - σ = 1.67824355 - 44 * (1 - σ) := by
        rw [ht]
        ring
      have h6 : 1 - waitTail σ t = (1 - σ) * Real.exp t *
          (1 - (1.67824355 - 44 * (1 - σ)) * Real.exp (1 - σ - 1)) := by
        rw [waitTail_eq_of_le_two hσ' h1.le h2, h4, h5]
        ring
      linarith
    · have h3 := late_bound (s := 1 - σ) hs0 (by linarith)
      rw [← ht] at h3
      have h4 := one_sub_waitTail_le_exp hσ (u := 2 * σ) (by linarith) h2.le
      have h5 : Real.exp (t - 2 * σ) * (1 - waitTail σ (2 * σ)) =
          (1 - σ) * Real.exp t * (1 - (1 - (1 - σ)) * Real.exp (-(1 - (1 - σ)))) := by
        have e1 : Real.exp (2 * σ - σ) = Real.exp (2 * σ) * Real.exp (-σ) := by
          rw [← Real.exp_add]
          ring_nf
        have e2 : Real.exp (t - 2 * σ) * Real.exp (2 * σ) = Real.exp t := by
          rw [← Real.exp_add]
          ring_nf
        rw [waitTail_eq_of_le_two hσ' (by linarith) le_rfl, e1, ← e2]
        ring_nf
      linarith

/-- The upper bound at `S = 102`, from one service time. -/
theorem bracket_102_le : bracket 45 0.9 (1 - 0.0361412) ≤ 2.6782444 := by
  have hσ : (1 - 0.0361412 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have h : waitQuantile (1 - 0.0361412) 0.9 ≤ 1.0518904 := by
    refine (waitQuantile_le_iff ⟨hσ.1.le, hσ.2⟩ (by norm_num) (by norm_num)).2 ?_
    rw [waitTail_eq_of_le_two hσ (by norm_num) (by norm_num)]
    have e1 : (1.0518904 : ℝ) = 1 + 0.0518904 := by norm_num
    have e2 : (1.0518904 - (1 - 0.0361412) : ℝ) = 0.0880316 := by norm_num
    have h1 : 2.7182818283 * (1 + 0.0518904 + 0.0518904 ^ 2 / 2 + 0.0518904 ^ 3 / 6 +
        0.0518904 ^ 4 / 24) ≤ Real.exp 1.0518904 := by
      rw [e1, Real.exp_add]
      exact mul_le_mul Real.exp_one_gt_d9.le (taylor_le_exp (by norm_num)) (by norm_num)
        (Real.exp_pos 1).le
    have h2 := exp_taylor_le (x := 0.0880316) (by norm_num) (by norm_num)
    rw [e2]
    norm_num at h1 h2 ⊢
    linarith
  unfold bracket
  linarith

theorem sharpConst_102 : |sharpConst 100 102 10 - 3.678244| < 5 * (10 : ℝ)⁻¹ ^ 7 := by
  have hb : ∀ σ, sharpBracket 100 102 10 σ = bracket 45 0.9 σ := by
    intro σ
    have e1 : ((100 : ℝ) - 10) / (102 - 100) = 45 := by norm_num
    have e2 : (1 : ℝ) - 10 / 100 = 0.9 := by norm_num
    rw [sharpBracket, bracket, e1, e2]
  have h1 := le_sharpConst (K := 100) (S := 102) (Δ := 10) fun σ hσ => by
    rw [hb]
    exact le_bracket_102 hσ
  have h2 := sharpConst_le (K := 100) (S := 102) (Δ := 10) (by norm_num) (by norm_num)
    (σ := 1 - 0.0361412) (by norm_num)
  rw [hb] at h2
  have h3 := bracket_102_le
  rw [abs_lt]
  norm_num
  constructor <;> linarith

/-! ## The constant at `S = 105` and the dividends `(5, 5)` -/

theorem log_bounds : 0.5877865 < Real.log 1.8 ∧ Real.log 1.8 < 0.5877875 := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_bound' (x := 0.5877865) (by norm_num) (by norm_num) (n := 9) (by norm_num)
    refine this.trans_lt ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  · rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 0.5877875) (by norm_num) 9
    refine lt_of_lt_of_le ?_ this
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num

theorem lam_105 : lam 100 105 10 = 1.8 := by
  unfold lam
  norm_num

theorem sharpConst_105 : sharpConst 100 105 10 = 2 + Real.log 1.8 := by
  have h := sharpConst_eq_two_add_log 100 105 10 (by norm_num) (by norm_num) (by norm_num)
  rw [lam_105] at h
  refine h (by norm_num) ?_
  have := log_bounds.2
  norm_num at this ⊢
  linarith

/-- The strikes of the dividends `(5, 5)`. -/
theorem strike_five_five :
    strike 100 ![5, 5] 0 = 90 ∧ strike 100 ![5, 5] 1 = 95 ∧ strike 100 ![5, 5] 2 = 100 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [strike, Fin.sum_univ_two, Fin.le_def] <;> norm_num

theorem isSchedule_five_five : IsSchedule 10 ![(5 : ℝ), 5] := by
  refine ⟨two_pos, fun l => ?_, ?_⟩
  · fin_cases l <;> simp
  · simp [Fin.sum_univ_two]
    norm_num

/-- The two sides of the linear program for the dividends `(5, 5)` in Section 7 of the written
proof. -/
theorem worstRatio_five_five.{u} : worstRatio.{u} 100 105 10 ![5, 5] = 12 / 5 := by
  obtain ⟨k0, k1, k2⟩ := strike_five_five
  have hsum : ∀ (i j : Fin 3) (f : Fin 2 → ℝ),
      ∑ l : Fin 2 with i ≤ l.castSucc ∧ l.castSucc < j, f l =
        (if i ≤ 0 ∧ 0 < j then f 0 else 0) + if i ≤ 1 ∧ 1 < j then f 1 else 0 := by
    intro i j f
    rw [Finset.sum_filter, Fin.sum_univ_two]
    rfl
  refine le_antisymm ?_ ?_
  · have hw : IsHedge (strike 100 ![(5 : ℝ), 5]) (1 / 20) ![1 / 2, 0] := by
      refine ⟨by norm_num, fun l => ?_, fun i j hij => ?_⟩
      · fin_cases l <;> simp
      · rw [hsum]
        change _ ≤ _ + ((if i ≤ 0 ∧ 0 < j then (strike 100 ![(5 : ℝ), 5] j -
          strike 100 ![(5 : ℝ), 5] 0) * (1 / 2) else 0) + if i ≤ 1 ∧ 1 < j then
          (strike 100 ![(5 : ℝ), 5] j - strike 100 ![(5 : ℝ), 5] 1) * 0 else 0)
        fin_cases i <;> fin_cases j <;> simp [Fin.lt_def] at hij ⊢ <;>
          simp only [k0, k1, k2] <;> norm_num
    have h := worstRatio_le_of_hedge.{u} (K := 100) (S := 105) (by norm_num) (by norm_num)
      isSchedule_five_five hw (by norm_num)
    rw [Fin.sum_univ_two] at h
    refine h.trans ?_
    simp
    norm_num
  · have h := le_worstRatio.{u} (K := 100) (S := 105) (by norm_num) (by norm_num)
      isSchedule_five_five (V := 7 / 5) fun s w hw => by
        have h02 := hw.cover 0 2 (by decide)
        have h12 := hw.cover 1 2 (by decide)
        rw [hsum] at h02 h12
        have e1 : (Fin.castSucc (0 : Fin 2)) = 0 := rfl
        have e2 : (Fin.castSucc (1 : Fin 2)) = 1 := rfl
        rw [ite_eq_left (by decide), ite_eq_left (by decide), e1, e2, k0, k1, k2] at h02
        rw [ite_eq_right (by decide), ite_eq_left (by decide), e2, k1, k2] at h12
        have := hw.w_nonneg 1
        rw [Fin.sum_univ_two]
        norm_num
        linarith
    norm_num at h ⊢
    linarith

/-- **The printed values** for `K = 100`, `Δ = 10`. At `S = 105`: `p = 0.9`, `a = 18`, `λ = 1.8`,
`M = 2 + ln 1.8 ≈ 2.587787`, and the dividends `(5, 5)` have worst ratio `12/5`. At `S = 102`:
`M ≈ 3.678244`, and the second condition of Theorem 2(1) fails. For `S ≥ 109`:
`M = 1 + 9/(S - 100)`, and every schedule has this same worst ratio. The decimals are correct to
within `5 · 10⁻⁷`. -/
theorem numerical_values.{u} :
    ((1 : ℝ) - 10 / 100 = 0.9 ∧ ((100 : ℝ) - 10) / (105 - 100) = 18 ∧ lam 100 105 10 = 1.8 ∧
      sharpConst 100 105 10 = 2 + Real.log 1.8 ∧
      |sharpConst 100 105 10 - 2.587787| < 5 * (10 : ℝ)⁻¹ ^ 7 ∧
      IsLUB (ratioSet.{u} 100 105 10 ![5, 5]) (12 / 5)) ∧
    (|sharpConst 100 102 10 - 3.678244| < 5 * (10 : ℝ)⁻¹ ^ 7 ∧
      ¬ Real.log (lam 100 102 10) ≤ 1 - (102 - 100) / (100 - 10)) ∧
    ∀ S : ℝ, 109 ≤ S → sharpConst 100 S 10 = 1 + 9 / (S - 100) ∧
      ∀ (n : ℕ) (D : Fin n → ℝ), IsSchedule 10 D →
        IsLUB (ratioSet.{u} 100 S 10 D) (1 + 9 / (S - 100)) := by
  refine ⟨⟨by norm_num, by norm_num, lam_105, sharpConst_105, ?_, ?_⟩, ⟨sharpConst_102, ?_⟩, ?_⟩
  · rw [sharpConst_105, abs_lt]
    have h1 := log_bounds.1
    have h2 := log_bounds.2
    norm_num at h1 h2 ⊢
    constructor <;> linarith
  · rw [← worstRatio_five_five.{u}]
    exact isLUB_worstRatio (by norm_num) (by norm_num) isSchedule_five_five
  · have e : lam 100 102 10 = 4.5 := by
      unfold lam
      norm_num
    have h : 1 < Real.log 4.5 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      refine Real.exp_one_lt_d9.trans ?_
      norm_num
    rw [e, not_le]
    refine lt_trans ?_ h
    norm_num
  · intro S hS
    have hS0 : 0 < S - 100 := by linarith
    have e : lam 100 S 10 = 9 / (S - 100) := by
      unfold lam
      field_simp
      norm_num
    have hl : lam 100 S 10 ≤ 1 := by
      rw [e, div_le_one hS0]
      linarith
    obtain ⟨h1, h2⟩ := (worstRatio_dichotomy.{u} 100 S 10 (by norm_num) (by norm_num)
      (by linarith)).1 hl
    rw [e] at h1
    refine ⟨h1, fun n D hD => ?_⟩
    rw [← h1, ← h2 n D hD]
    exact isLUB_worstRatio (by norm_num) (by linarith) hD

end AmericanCallSharpCeilingBlackQuotes
