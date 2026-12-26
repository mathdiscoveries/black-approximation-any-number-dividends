/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallSharpCeilingBlackQuotes.Renewal
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.LinearCombination

/-!
# Erlang's formula for the tail of the waiting time

The explicit alternating sum satisfies the renewal equation, so it is the tail (Lemma 1(b) of the
written proof).
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace AmericanCallSharpCeilingBlackQuotes

/-- The function `(-1)^k x^k e^x / k!`. -/
noncomputable def erlangTerm (k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * x ^ k * Real.exp x / (k.factorial : ℝ)

/-- The same function, cut off at `0`: the `k`-th term of the sum, as a function of `t - k σ`. -/
noncomputable def erlangCut (k : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then erlangTerm k x else 0

theorem erlangTerm_continuous (k : ℕ) : Continuous (erlangTerm k) := by
  unfold erlangTerm
  fun_prop

theorem hasDerivAt_erlangTerm_zero (x : ℝ) : HasDerivAt (erlangTerm 0) (erlangTerm 0 x) x := by
  have : erlangTerm 0 = Real.exp := by
    funext x
    simp [erlangTerm]
  rw [this]
  exact Real.hasDerivAt_exp x

theorem hasDerivAt_erlangTerm_succ (k : ℕ) (x : ℝ) :
    HasDerivAt (erlangTerm (k + 1)) (erlangTerm (k + 1) x - erlangTerm k x) x := by
  have h := (((hasDerivAt_pow (k + 1) x).const_mul ((-1 : ℝ) ^ (k + 1))).mul
    (Real.hasDerivAt_exp x)).div_const ((k + 1).factorial : ℝ)
  refine h.congr_deriv ?_
  have h1 : ((k + 1).factorial : ℝ) = (k + 1) * k.factorial := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have h2 : (k.factorial : ℝ) ≠ 0 := by positivity
  have h3 : (k : ℝ) + 1 ≠ 0 := by positivity
  simp only [erlangTerm]
  rw [h1]
  field_simp
  push_cast
  ring

theorem erlangCut_measurable (k : ℕ) : Measurable (erlangCut k) :=
  Measurable.ite measurableSet_Ici (erlangTerm_continuous k).measurable measurable_const

theorem erlangCut_intervalIntegrable (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (erlangCut k) volume a b := by
  have h : erlangCut k = (Set.Ici (0 : ℝ)).indicator (erlangTerm k) := by
    funext x
    simp [erlangCut, Set.indicator_apply]
  rw [h, intervalIntegrable_iff]
  exact ((erlangTerm_continuous k).intervalIntegrable a b).def'.indicator measurableSet_Ici

theorem integral_erlangCut_of_nonpos (k : ℕ) {x : ℝ} (hx : x ≤ 0) :
    ∫ u in (0 : ℝ)..x, erlangCut k u = 0 := by
  rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx,
    integral_Ioc_eq_integral_Ioo, setIntegral_eq_zero_of_forall_eq_zero, neg_zero]
  intro u hu
  simp [erlangCut, not_le.2 hu.2]

theorem integral_erlangCut_of_nonneg (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∫ u in (0 : ℝ)..x, erlangCut k u = ∫ u in (0 : ℝ)..x, erlangTerm k u := by
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le hx] at hu
  simp [erlangCut, hu.1]

/-- The primitive of the first term. -/
theorem erlangCut_zero_eq {x : ℝ} (hx : 0 ≤ x) :
    erlangCut 0 x = 1 + ∫ u in (0 : ℝ)..x, erlangCut 0 u := by
  rw [integral_erlangCut_of_nonneg 0 hx, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hasDerivAt_erlangTerm_zero u) ((erlangTerm_continuous 0).intervalIntegrable _ _)]
  simp [erlangCut, hx, erlangTerm]

/-- The primitive of the later terms, from `f_k' = f_k - f_{k-1}(· - σ)`. -/
theorem erlangCut_succ_eq (k : ℕ) (x : ℝ) :
    erlangCut (k + 1) x = (∫ u in (0 : ℝ)..x, erlangCut (k + 1) u) -
      ∫ u in (0 : ℝ)..x, erlangCut k u := by
  rcases le_total x 0 with hx | hx
  · rw [integral_erlangCut_of_nonpos _ hx, integral_erlangCut_of_nonpos _ hx, sub_zero]
    rcases hx.eq_or_lt with rfl | hx
    · simp [erlangCut, erlangTerm]
    · simp [erlangCut, not_le.2 hx]
  · rw [integral_erlangCut_of_nonneg _ hx, integral_erlangCut_of_nonneg _ hx,
      ← intervalIntegral.integral_sub ((erlangTerm_continuous _).intervalIntegrable _ _)
        ((erlangTerm_continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_erlangTerm_succ k u)
        (((erlangTerm_continuous _).sub (erlangTerm_continuous _)).intervalIntegrable _ _)]
    simp [erlangCut, hx, erlangTerm]

/-- The partial sums `v` of Lemma 1(b), without the factor `1 - σ`. -/
noncomputable def erlangSum (σ : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, erlangCut k (t - k * σ)

theorem erlangSum_of_neg {σ t : ℝ} (hσ : 0 ≤ σ) (N : ℕ) (ht : t < 0) : erlangSum σ N t = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  have : 0 ≤ (k : ℝ) * σ := by positivity
  simp [erlangCut, not_le.2 (show t - k * σ < 0 by linarith)]

theorem erlangCut_shift_intervalIntegrable (σ : ℝ) (k : ℕ) (a b : ℝ) :
    IntervalIntegrable (fun u => erlangCut k (u - k * σ)) volume a b := by
  simpa using (erlangCut_intervalIntegrable k (a - k * σ) (b - k * σ)).comp_sub_right (k * σ)

theorem erlangSum_intervalIntegrable (σ : ℝ) (N : ℕ) (a b : ℝ) :
    IntervalIntegrable (erlangSum σ N) volume a b := by
  have h : erlangSum σ N = ∑ k ∈ Finset.range N, fun u => erlangCut k (u - k * σ) := by
    funext u
    simp [erlangSum]
  rw [h]
  exact IntervalIntegrable.sum _ fun k _ => erlangCut_shift_intervalIntegrable σ k a b

theorem integral_erlangCut_shift {σ : ℝ} (hσ : 0 ≤ σ) (k : ℕ) (t : ℝ) :
    ∫ u in (0 : ℝ)..t, erlangCut k (u - k * σ) = ∫ u in (0 : ℝ)..(t - k * σ), erlangCut k u := by
  rw [intervalIntegral.integral_comp_sub_right (fun u => erlangCut k u) (k * σ)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (erlangCut_intervalIntegrable k (0 - k * σ) 0) (erlangCut_intervalIntegrable k 0 _),
    intervalIntegral.integral_symm, integral_erlangCut_of_nonpos k
      (by have : 0 ≤ (k : ℝ) * σ := by positivity
          linarith), neg_zero, zero_add]

/-- The integrated differential equation `v' = v - v(· - σ)`, for partial sums. -/
theorem erlangSum_succ_eq {σ : ℝ} (hσ : 0 ≤ σ) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    erlangSum σ (N + 1) t = 1 + (∫ u in (0 : ℝ)..t, erlangSum σ (N + 1) u) -
      ∫ u in (0 : ℝ)..(t - σ), erlangSum σ N u := by
  have hI : ∀ (N : ℕ) (s : ℝ), ∫ u in (0 : ℝ)..s, erlangSum σ N u =
      ∑ k ∈ Finset.range N, ∫ u in (0 : ℝ)..(s - k * σ), erlangCut k u := by
    intro N s
    simp only [erlangSum]
    rw [intervalIntegral.integral_finsetSum fun k _ => erlangCut_shift_intervalIntegrable σ k 0 s]
    exact Finset.sum_congr rfl fun k _ => integral_erlangCut_shift hσ k s
  rw [hI, hI, erlangSum, Finset.sum_range_succ', Finset.sum_range_succ']
  have h0 := erlangCut_zero_eq ht
  have h1 : ∑ k ∈ Finset.range N, erlangCut (k + 1) (t - ((k + 1 : ℕ) : ℝ) * σ) =
      ∑ k ∈ Finset.range N, (∫ u in (0 : ℝ)..(t - ((k + 1 : ℕ) : ℝ) * σ), erlangCut (k + 1) u) -
        ∑ k ∈ Finset.range N, ∫ u in (0 : ℝ)..(t - σ - k * σ), erlangCut k u := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h2 : t - σ - k * σ = t - ((k + 1 : ℕ) : ℝ) * σ := by
      push_cast
      ring
    rw [h2]
    exact erlangCut_succ_eq k _
  rw [h1]
  simp only [Nat.cast_zero, zero_mul, sub_zero]
  linarith

/-- Terms that start after `t` do not contribute. -/
theorem erlangSum_eq_of_lt {σ t : ℝ} (hσ : 0 ≤ σ) {N N' : ℕ} (hN : N ≤ N') (ht : t < N * σ) :
    erlangSum σ N' t = erlangSum σ N t := by
  refine (Finset.sum_subset (Finset.range_mono hN) fun k _ hk => ?_).symm
  have h1 : (N : ℝ) ≤ k := by
    exact_mod_cast not_lt.1 fun h => hk (Finset.mem_range.2 h)
  have h2 : (N : ℝ) * σ ≤ k * σ := mul_le_mul_of_nonneg_right h1 hσ
  simp [erlangCut, not_le.2 (show t - k * σ < 0 by linarith)]

theorem integral_erlangSum_of_nonpos {σ : ℝ} (hσ : 0 ≤ σ) (N : ℕ) {x : ℝ} (hx : x ≤ 0) :
    ∫ u in (0 : ℝ)..x, erlangSum σ N u = 0 := by
  rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx,
    integral_Ioc_eq_integral_Ioo, setIntegral_eq_zero_of_forall_eq_zero, neg_zero]
  exact fun u hu => erlangSum_of_neg hσ N hu.2

/-- Lemma 1(b) for a partial sum with enough terms. -/
theorem waitTail_eq_erlangSum {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} {t : ℝ} (ht : 0 ≤ t)
    (htN : t < N * σ) : waitTail σ t = 1 - (1 - σ) * erlangSum σ N t := by
  have hσ' : σ ∈ Set.Ico (0 : ℝ) 1 := ⟨hσ.1.le, hσ.2⟩
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := Nat.exists_eq_succ_of_ne_zero (by
    rintro rfl
    simp at htN
    linarith)
  let w : ℝ → ℝ := fun s => 1 - (1 - σ) * erlangSum σ (M + 1) s
  have hwneg : ∀ s < 0, w s = 1 := fun s hs => by
    simp [w, erlangSum_of_neg hσ.1.le _ hs]
  have hwint : ∀ a b, IntervalIntegrable w volume a b := fun a b =>
    intervalIntegrable_const.sub ((erlangSum_intervalIntegrable σ _ a b).const_mul _)
  have hweq : ∀ s, 0 ≤ s → s ≤ t → w s = ∫ v in (s - σ)..s, w v := by
    intro s hs hst
    have h1 := erlangSum_succ_eq hσ.1.le M hs
    have h2 : ∫ u in (0 : ℝ)..(s - σ), erlangSum σ M u =
        ∫ u in (0 : ℝ)..(s - σ), erlangSum σ (M + 1) u := by
      rcases le_total (s - σ) 0 with hs0 | hs0
      · rw [integral_erlangSum_of_nonpos hσ.1.le _ hs0, integral_erlangSum_of_nonpos hσ.1.le _ hs0]
      refine intervalIntegral.integral_congr fun u hu => ?_
      refine (erlangSum_eq_of_lt hσ.1.le (Nat.le_succ M) ?_).symm
      push_cast at htN
      rw [Set.uIcc_of_le hs0] at hu
      linarith [hu.2]
    have h3 : ∫ v in (s - σ)..s, w v = σ - (1 - σ) *
        ((∫ u in (0 : ℝ)..s, erlangSum σ (M + 1) u) -
          ∫ u in (0 : ℝ)..(s - σ), erlangSum σ (M + 1) u) := by
      rw [intervalIntegral.integral_interval_sub_left (erlangSum_intervalIntegrable σ _ _ _)
        (erlangSum_intervalIntegrable σ _ _ _)]
      simp only [w]
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((erlangSum_intervalIntegrable σ _ _ _).const_mul _), intervalIntegral.integral_const_mul]
      simp
    rw [h3, ← h2]
    simp only [w]
    linear_combination (-(1 - σ)) * h1
  -- the difference with the tail is bounded on `(-∞, t]`
  obtain ⟨C, hC⟩ : ∃ C, ∀ s ≤ t, |waitTail σ s - w s| ≤ C := by
    have h1 : ∀ s ≤ t, |erlangSum σ (M + 1) s| ≤
        ∑ k ∈ Finset.range (M + 1), t ^ k * Real.exp t / (k.factorial : ℝ) := by
      intro s hs
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      unfold erlangCut
      split_ifs with h
      · have h2 : s - k * σ ≤ t := by
          have : 0 ≤ (k : ℝ) * σ := mul_nonneg (Nat.cast_nonneg k) hσ.1.le
          linarith
        rw [erlangTerm, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (pow_nonneg h k), Real.abs_exp, Nat.abs_cast]
        gcongr
      · rw [abs_zero]
        positivity
    refine ⟨2 + (1 - σ) * ∑ k ∈ Finset.range (M + 1), t ^ k * Real.exp t / (k.factorial : ℝ),
      fun s hs => ?_⟩
    have h2 := abs_le.1 (h1 s hs)
    have h3 := waitTail_nonneg σ s
    have h4 := waitTail_le_one hσ' s
    have h5 : 0 < 1 - σ := by linarith [hσ.2]
    have h6 := mul_le_mul_of_nonneg_left h2.1 h5.le
    have h7 := mul_le_mul_of_nonneg_left h2.2 h5.le
    rw [abs_le]
    constructor <;> simp only [w] <;> linarith
  have h := renewal_unique hσ' (d := fun s => waitTail σ s - w s)
    (fun s hs => by simp only [waitTail_of_neg hσ' hs, hwneg s hs, sub_self]) hC
    (fun s hs hst => by
      rw [intervalIntegral.integral_sub (waitTail_intervalIntegrable hσ' _ _) (hwint _ _),
        ← waitTail_renewal hσ' hs, ← hweq s hs hst]) t le_rfl
  linarith

/-- **Erlang's formula** for the tail of the waiting time, `0 < σ < 1` and `t ≥ 0`. The sum runs
over the integers `0 ≤ k ≤ t / σ`. -/
theorem waitTail_eq (σ t : ℝ) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (ht : 0 ≤ t) :
    waitTail σ t = 1 - (1 - σ) * ∑ k ∈ Finset.range (⌊t / σ⌋₊ + 1),
      (-1 : ℝ) ^ k * (t - k * σ) ^ k * Real.exp (t - k * σ) / (k.factorial : ℝ) := by
  have h1 : t < ((⌊t / σ⌋₊ + 1 : ℕ) : ℝ) * σ := by
    have := Nat.lt_floor_add_one (t / σ)
    rw [div_lt_iff₀ hσ.1] at this
    exact_mod_cast this
  rw [waitTail_eq_erlangSum hσ ht h1]
  congr 2
  refine Finset.sum_congr rfl fun k hk => ?_
  have h2 : (k : ℝ) ≤ t / σ := (Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).trans
    (Nat.floor_le (div_nonneg ht hσ.1.le))
  rw [le_div_iff₀ hσ.1] at h2
  rw [erlangCut, ite_eq_left (by linarith)]
  rfl

end AmericanCallSharpCeilingBlackQuotes
