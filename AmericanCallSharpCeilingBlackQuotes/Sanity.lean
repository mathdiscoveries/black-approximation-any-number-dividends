/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallSharpCeilingBlackQuotes.Main
public import AmericanCallSharpCeilingBlackQuotes.TestMarkets

/-!
# Witnesses and tests

The first part gives, for every compared theorem, values that satisfy all of its hypotheses. For a
theorem without hypotheses in front, it gives values for the hypotheses inside the statement. The
second part has, for every definition of `Challenge.lean`, a test that holds and a test that fails.
The tests of prices use a market whose price is constantly `95`, with strikes `90` and `100` for two
exercise dates and `90 + 10 t` in continuous time.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace AmericanCallSharpCeilingBlackQuotes.Sanity

open AmericanCallSharpCeilingBlackQuotes

/-! ## Witnesses for the hypotheses -/

theorem waitingLaw_unique_stationary_nonvacuous : ∃ (σ : ℝ) (_ : σ ∈ Set.Ico (0 : ℝ) 1), True :=
  ⟨1 / 2, by norm_num, trivial⟩

theorem waitTail_eq_nonvacuous :
    ∃ (σ : ℝ) (t : ℝ) (_ : σ ∈ Set.Ioo (0 : ℝ) 1) (_ : 0 ≤ t), True :=
  ⟨1 / 2, 1, by norm_num, by norm_num, trivial⟩

theorem waitQuantile_isLeast_nonvacuous :
    ∃ (σ : ℝ) (x : ℝ) (_ : σ ∈ Set.Ico (0 : ℝ) 1) (_ : x ∈ Set.Ioc (0 : ℝ) 1), True :=
  ⟨1 / 2, 1 / 4, by norm_num, by norm_num, trivial⟩

theorem sharpConst_isLeast_nonvacuous :
    ∃ (K : ℝ) (S : ℝ) (Δ : ℝ) (_ : 0 < Δ) (_ : Δ < K) (_ : K < S), True :=
  ⟨100, 105, 10, by norm_num, by norm_num, by norm_num, trivial⟩

theorem worstRatio_of_le_strike_nonvacuous :
    ∃ (K : ℝ) (S : ℝ) (Δ : ℝ) (_ : 0 < Δ) (_ : Δ < K) (_ : Δ < S) (_ : S ≤ K), True :=
  ⟨100, 95, 10, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem american_le_sharpConst_mul_black_nonvacuous :
    ∃ (K : ℝ) (S : ℝ) (Δ : ℝ) (_ : 0 < Δ) (_ : Δ < K) (_ : K < S) (n : ℕ) (D : Fin n → ℝ)
      (_ : IsSchedule Δ D), True :=
  ⟨100, 105, 10, by norm_num, by norm_num, by norm_num, 2, ![5, 5],
    ⟨by norm_num, by intro l; fin_cases l <;> norm_num, by norm_num [Fin.sum_univ_two]⟩, trivial⟩

theorem worstRatio_tendsto_sharpConst_nonvacuous :
    ∃ (K : ℝ) (S : ℝ) (Δ : ℝ) (_ : 0 < Δ) (_ : Δ < K) (_ : K < S), True :=
  ⟨100, 105, 10, by norm_num, by norm_num, by norm_num, trivial⟩

/-- Schedules as in the limit statement: `m + 1` equal dividends with total `10`. -/
theorem worstRatio_tendsto_sharpConst_schedules :
    ∃ (n : ℕ → ℕ) (D : (m : ℕ) → Fin (n m) → ℝ), (∀ m, IsSchedule 10 (D m)) ∧
      Tendsto (fun m => ⨆ l, D m l) atTop (𝓝 0) := by
  refine ⟨fun m => m + 1, fun m _ => 10 / (m + 1), fun m => ⟨Nat.succ_pos m, fun _ => by positivity, ?_⟩,
    ?_⟩
  · have : (m : ℝ) + 1 ≠ 0 := by positivity
    simp
    field_simp
  · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 10 |>.congr
      fun m => by simp [div_eq_mul_inv]

theorem worstRatio_dichotomy_nonvacuous :
    ∃ (K : ℝ) (S : ℝ) (Δ : ℝ) (_ : 0 < Δ) (_ : Δ < K) (_ : K < S), True :=
  ⟨100, 105, 10, by norm_num, by norm_num, by norm_num, trivial⟩

/-- Both cases of the dichotomy occur. -/
theorem worstRatio_dichotomy_cases : lam 100 120 10 ≤ 1 ∧ 1 < lam 100 105 10 := by
  norm_num [lam]

theorem sharpConst_eq_two_add_log_nonvacuous :
    ∃ (K : ℝ) (S : ℝ) (Δ : ℝ) (_ : 0 < Δ) (_ : Δ < K) (_ : K < S) (_ : 1 ≤ lam K S Δ)
      (_ : Real.log (lam K S Δ) ≤ 1 - (S - K) / (K - Δ)), True := by
  refine ⟨100, 105, 10, by norm_num, by norm_num, by norm_num, by norm_num [lam], ?_, trivial⟩
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < lam 100 105 10 by norm_num [lam])
  refine h.trans ?_
  norm_num [lam]

theorem sharpConst_bracket_nonvacuous :
    ∃ (K : ℝ) (S : ℝ) (Δ : ℝ) (_ : 0 < Δ) (_ : Δ < K) (_ : K < S), True :=
  ⟨100, 102, 10, by norm_num, by norm_num, by norm_num, trivial⟩

theorem sharpConst_asymptotic_nonvacuous : ∃ (K : ℝ) (Δ : ℝ) (_ : 0 < Δ) (_ : Δ < K), True :=
  ⟨100, 10, by norm_num, by norm_num, trivial⟩

theorem american_le_hedge_nonvacuous :
    ∃ (K : ℝ) (S : ℝ) (Δ : ℝ) (_ : 0 < Δ) (_ : Δ < K) (_ : Δ < S) (n : ℕ) (D : Fin n → ℝ)
      (_ : IsSchedule Δ D) (σ : ℝ) (_ : σ ∈ Set.Ioo (0 : ℝ) 1), True :=
  ⟨100, 105, 10, by norm_num, by norm_num, by norm_num, 2, ![5, 5],
    ⟨by norm_num, by intro l; fin_cases l <;> norm_num, by norm_num [Fin.sum_univ_two]⟩,
    1 / 2, by norm_num, trivial⟩

/-- The strikes `90 + 10 t` are a profile with `K = 100`, `Δ = 10`, `T = 1`. -/
theorem isProfile_linear : IsProfile 100 10 1 linearProfile := by
  refine ⟨?_, ?_, by norm_num [linearProfile], by norm_num [linearProfile]⟩
  · unfold linearProfile
    fun_prop
  · intro s _ t _ hst
    simp only [linearProfile]
    linarith

theorem continuous_dividends_nonvacuous :
    ∃ (K : ℝ) (S : ℝ) (Δ : ℝ) (T : ℝ) (k : ℝ → ℝ) (_ : 0 < Δ) (_ : Δ < K) (_ : Δ < S)
      (_ : 0 < T) (_ : IsProfile K Δ T k), True :=
  ⟨100, 105, 10, 1, linearProfile, by norm_num, by norm_num, by norm_num, by norm_num,
    isProfile_linear, trivial⟩

/-- Values for the hypotheses inside `american_isLUB`: a market of each kind and a profile. -/
theorem american_isLUB_inner :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω), Nonempty (Market μ 1 95)) ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : ContinuousMarket μ 1 95)
      (k : ℝ → ℝ), (0 : ℝ) < 10 ∧ (10 : ℝ) < 100 ∧ (0 : ℝ) < 1 ∧ IsProfile 100 10 1 k :=
  ⟨⟨Unit, inferInstance, Measure.dirac (), ⟨constMarket _ 1 95 (by norm_num)⟩⟩,
    Unit, inferInstance, Measure.dirac (), constContinuousMarket _ 1 95 (by norm_num),
    linearProfile, by norm_num, by norm_num, by norm_num, isProfile_linear⟩

/-- Values for the hypotheses inside `numerical_values`. -/
theorem numerical_values_inner :
    ∃ S : ℝ, 109 ≤ S ∧ ∃ (n : ℕ) (D : Fin n → ℝ), IsSchedule 10 D :=
  ⟨110, by norm_num, 2, ![5, 5],
    by norm_num, by intro l; fin_cases l <;> norm_num, by norm_num [Fin.sum_univ_two]⟩

/-- Values for the hypotheses inside `uniform_black_constant`: stock prices on both sides of the
strike, a service time, a probability law and a level. -/
theorem uniform_black_constant_inner :
    (∃ K S Δ : ℝ, 0 < Δ ∧ Δ < K ∧ Δ < S ∧ K < S) ∧ (∃ K S Δ : ℝ, 0 < Δ ∧ Δ < K ∧ Δ < S ∧ ¬ K < S) ∧
    ∃ σ ∈ Set.Ico (0 : ℝ) 1, IsProbabilityMeasure (waitingLaw σ) ∧ ∃ x : ℝ, x ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨⟨100, 105, 10, by norm_num⟩, ⟨100, 95, 10, by norm_num⟩, 1 / 2, by norm_num,
    isProbabilityMeasure_waitingLaw (by norm_num), 1 / 4, by norm_num⟩

/-! ## Schedules and strikes -/

theorem isSchedule_holds : IsSchedule 10 ![4, 6] :=
  ⟨by norm_num, by intro l; fin_cases l <;> norm_num, by norm_num [Fin.sum_univ_two]⟩

/-- The dividends must be positive. -/
theorem isSchedule_fails : ¬ IsSchedule 10 ![12, -2] := fun h => by
  have := h.2.1 1
  norm_num at this

/-- The dividends must add up to the total. -/
theorem isSchedule_fails_total : ¬ IsSchedule 10 ![4, 5] := fun h => by
  have := h.2.2
  norm_num [Fin.sum_univ_two] at this

/-- Before the first of the dividends `4, 6` both are outstanding, before the second only `6`. -/
theorem strike_holds :
    strike 100 ![4, 6] 0 = 90 ∧ strike 100 ![4, 6] 1 = 94 ∧ strike 100 ![4, 6] 2 = 100 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [strike, Fin.sum_univ_two, Fin.le_def]

theorem strike_fails : strike 100 ![4, 6] 1 ≠ 96 := by
  norm_num [strike, Fin.sum_univ_two, Fin.le_def]

/-- The strikes `90` and `100` used below. -/
theorem strike_one_dividend : strike 100 ![10] = ![90, 100] := by
  funext i
  fin_cases i <;> norm_num [strike, Fin.le_def]

/-! ## Markets and prices -/

theorem market_holds : Nonempty (Market (Measure.dirac ()) 1 95) :=
  ⟨constMarket _ 1 95 (by norm_num)⟩

/-- A nonnegative process cannot start at `-1`. -/
theorem market_fails : ¬ Nonempty (Market (Measure.dirac ()) 1 (-1)) := by
  rintro ⟨M⟩
  have h0 := M.nonneg 0
  have h1 := M.start
  rw [ae_dirac_eq] at h0 h1
  have h2 : (0 : ℝ) ≤ M.F 0 () := h0
  have h3 : M.F 0 () = -1 := h1
  linarith

theorem isExerciseRule_holds :
    Market.IsExerciseRule (constMarket (Measure.dirac ()) 1 95 (by norm_num)) fun _ => 0 :=
  fun _ => .const _

/-- A rule may not use information that is not available: here nothing is known, and the rule
depends on the outcome. -/
theorem isExerciseRule_fails :
    ¬ Market.IsExerciseRule (constMarket (Measure.dirac true) 1 95 (by norm_num))
      fun ω => if ω then 0 else 1 := by
  intro h
  have h0 := MeasurableSpace.measurableSet_bot_iff.1 (h 0)
  rcases h0 with h0 | h0
  · have : true ∈ {ω : Bool | (if ω then (0 : Fin 2) else 1) ≤ 0} := by simp
    rw [h0] at this
    exact this
  · have : false ∈ {ω : Bool | (if ω then (0 : Fin 2) else 1) ≤ 0} := by
      rw [h0]
      trivial
    simp at this

theorem european_holds :
    Market.european (constMarket (Measure.dirac ()) 1 95 (by norm_num)) ![90, 100] 0 = 5 := by
  rw [constMarket_european]
  norm_num

theorem european_fails :
    Market.european (constMarket (Measure.dirac ()) 1 95 (by norm_num)) ![90, 100] 1 ≠ -5 := by
  rw [constMarket_european]
  norm_num

theorem payoff_holds :
    Market.payoff (constMarket (Measure.dirac ()) 1 95 (by norm_num)) ![90, 100] (fun _ => 0) =
      5 :=
  european_holds

theorem payoff_fails :
    Market.payoff (constMarket (Measure.dirac ()) 1 95 (by norm_num)) ![90, 100] (fun _ => 1) ≠
      5 := by
  change Market.european (constMarket (Measure.dirac ()) 1 95 (by norm_num)) ![90, 100] 1 ≠ 5
  rw [constMarket_european]
  norm_num

theorem black_holds :
    Market.black (constMarket (Measure.dirac ()) 1 95 (by norm_num)) ![90, 100] = 5 := by
  refine le_antisymm (ciSup_le fun i => ?_) ?_
  · rw [constMarket_european]
    fin_cases i <;> norm_num
  · exact european_holds.ge.trans (Market.european_le_black _ _ 0)

/-- Black's approximation is the largest European price, not the last one, which is `0` here. -/
theorem black_fails :
    Market.black (constMarket (Measure.dirac ()) 1 95 (by norm_num)) ![90, 100] ≠ 0 := by
  rw [black_holds]
  norm_num

theorem american_holds :
    Market.american (constMarket (Measure.dirac ()) 1 95 (by norm_num)) ![90, 100] = 5 := by
  rw [constMarket_american_eq_black, black_holds]

theorem american_fails :
    Market.american (constMarket (Measure.dirac ()) 1 95 (by norm_num)) ![90, 100] ≠ 10 := by
  rw [american_holds]
  norm_num

theorem ratioSet_holds : 1 ∈ ratioSet.{0} 100 105 10 ![10] := by
  have h : (105 : ℝ) - 10 = 95 := by norm_num
  rw [ratioSet, h, strike_one_dividend]
  refine ⟨Unit, inferInstance, Measure.dirac (), constMarket _ 1 95 (by norm_num), ?_, ?_⟩
  · rw [black_holds]
    norm_num
  · rw [black_holds, american_holds]
    norm_num

/-- The American price is at least every European price. -/
theorem ratioSet_fails : ¬ (1 / 2 ∈ ratioSet.{0} 100 105 10 ![10]) := fun h => by
  have := one_le_of_mem_ratioSet h
  norm_num at this

theorem worstRatio_holds : 1 ≤ worstRatio.{0} 100 105 10 ![10] ∧
    worstRatio.{0} 100 105 10 ![10] ≤ 2 := by
  refine ⟨le_csSup ⟨2, fun r hr => ?_⟩ ratioSet_holds, csSup_le ⟨1, ratioSet_holds⟩ fun r hr => ?_⟩
  all_goals
    have := le_of_mem_ratioSet hr
    norm_num at this
    exact this

theorem worstRatio_fails : worstRatio.{0} 100 105 10 ![10] ≠ 0 := fun h => by
  have := worstRatio_holds.1
  rw [h] at this
  norm_num at this

theorem allRatios_holds : 1 ∈ allRatios.{0} 100 105 10 :=
  ⟨1, ![10], ⟨by norm_num, by intro l; fin_cases l; norm_num, by norm_num⟩, ratioSet_holds⟩

theorem allRatios_fails : ¬ (1 / 2 ∈ allRatios.{0} 100 105 10) := by
  rintro ⟨n, D, -, h⟩
  have := one_le_of_mem_ratioSet h
  norm_num at this

/-! ## The waiting time -/

theorem geometricLaw_holds : geometricLaw (1 / 2) {1} = ENNReal.ofReal (1 / 4) := by
  rw [geometricLaw_singleton]
  norm_num

theorem geometricLaw_fails : geometricLaw (1 / 2) {0} ≠ 1 := by
  rw [geometricLaw_singleton, ← ENNReal.ofReal_one]
  intro h
  rw [ENNReal.ofReal_eq_ofReal_iff (by norm_num) (by norm_num)] at h
  norm_num at h

/-- At half load the next customer waits with probability `1/2`. -/
theorem waitingLaw_holds : (waitingLaw (1 / 2)).real (Set.Ioi 0) = 1 / 2 :=
  waitTail_zero (σ := 1 / 2) (by norm_num)

theorem waitingLaw_fails : waitingLaw (1 / 2) ≠ Measure.dirac 0 := fun h => by
  have := waitingLaw_holds
  rw [h] at this
  norm_num [measureReal_def] at this

theorem waitTail_holds : waitTail (3 / 4) 0 = 3 / 4 :=
  waitTail_zero (by norm_num)

theorem waitTail_fails : waitTail (3 / 4) 0 ≠ 1 / 4 := by
  rw [waitTail_holds]
  norm_num

theorem waitQuantile_holds : waitQuantile (1 / 2) (3 / 5) = 0 :=
  waitQuantile_eq_zero (by norm_num) (by norm_num)

theorem waitQuantile_fails : waitQuantile (1 / 2) (1 / 4) ≠ 0 :=
  (waitQuantile_pos (by norm_num) (by norm_num) (by norm_num)).ne'

/-- With no service time nobody ever waits. -/
theorem nextWait_holds : nextWait 0 (Measure.dirac 0) = Measure.dirac 0 := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have h0 : ∀ᵐ e ∂(ProbabilityTheory.expMeasure 1), 0 ≤ e := by
    have h1 : (ProbabilityTheory.expMeasure 1) (Set.Iic 0) = 0 := by
      rw [← ProbabilityTheory.ofReal_cdf, ProbabilityTheory.cdf_expMeasure_eq one_pos]
      norm_num
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with e he
    exact (not_le.1 he).le
  rw [nextWait, Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop)]
  have h2 : ((fun x : ℝ × ℝ => max (x.1 + 0 - x.2) 0) ∘ Prod.mk 0)
      =ᵐ[ProbabilityTheory.expMeasure 1] fun _ => (0 : ℝ) := by
    filter_upwards [h0] with e he
    simp [he]
  rw [Measure.map_congr h2, Measure.map_const, measure_univ, one_smul]

/-- With service time `1/2`, the customer after one who did not wait may have to wait. -/
theorem nextWait_fails : nextWait (1 / 2) (Measure.dirac 0) ≠ Measure.dirac 0 := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  intro h
  have h1 := congrArg (fun π : Measure ℝ => π (Set.Ioi 0)) h
  simp only [nextWait] at h1
  rw [Measure.dirac_prod, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_apply (by fun_prop) measurableSet_Ioi,
    Measure.dirac_apply' _ measurableSet_Ioi] at h1
  have h2 : Set.Iic (1 / 4 : ℝ) ⊆
      ((fun x : ℝ × ℝ => max (x.1 + 1 / 2 - x.2) 0) ∘ Prod.mk 0) ⁻¹' Set.Ioi 0 := by
    intro e he
    have he' : e ≤ 1 / 4 := he
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_Ioi, lt_max_iff]
    left
    linarith
  have h3 := measure_mono_null h2 (h1.trans (by simp))
  rw [← ProbabilityTheory.ofReal_cdf, ProbabilityTheory.cdf_expMeasure_eq one_pos,
    ENNReal.ofReal_eq_zero] at h3
  norm_num at h3

/-! ## The constant -/

/-- At `σ = 0` nobody waits, and the bracket is `a = 18`. -/
theorem sharpBracket_holds : sharpBracket 100 105 10 0 = 18 := by
  rw [sharpBracket, waitQuantile_eq_zero (by norm_num) (by norm_num)]
  norm_num

theorem sharpBracket_fails : sharpBracket 100 105 10 (9 / 10) ≠ 18 := by
  rw [sharpBracket, waitQuantile_eq_zero (by norm_num) (by norm_num)]
  norm_num

theorem sharpConst_holds : 1 ≤ sharpConst 100 105 10 ∧ sharpConst 100 105 10 ≤ 14 / 5 := by
  have hnn : ∀ y ∈ sharpBracket 100 105 10 '' Set.Ico 0 1, 0 ≤ y := by
    rintro _ ⟨σ, hσ, rfl⟩
    have h1 := waitQuantile_nonneg σ (1 - 10 / 100)
    have h2 : 0 ≤ ((100 : ℝ) - 10) / (105 - 100) * (1 - σ) :=
      mul_nonneg (by norm_num) (by linarith [hσ.2])
    exact add_nonneg h2 h1
  constructor
  · have := Real.sInf_nonneg hnn
    rw [sharpConst]
    linarith
  · have h : sInf (sharpBracket 100 105 10 '' Set.Ico 0 1) ≤ sharpBracket 100 105 10 (9 / 10) :=
      csInf_le ⟨0, hnn⟩ ⟨9 / 10, by norm_num, rfl⟩
    rw [sharpBracket, waitQuantile_eq_zero (σ := 9 / 10) (by norm_num) (by norm_num)] at h
    rw [sharpConst]
    norm_num at h ⊢
    linarith

/-- The constant `3` is not the best one here. -/
theorem sharpConst_fails : sharpConst 100 105 10 ≠ 3 := fun h => by
  have := sharpConst_holds.2
  rw [h] at this
  norm_num at this

theorem lam_holds : lam 100 105 10 = 9 / 5 := by
  norm_num [lam]

theorem lam_fails : lam 100 102 10 ≠ 1 := by
  norm_num [lam]

/-- With strikes `2` and `12` the hedge at `σ = 1/2` holds a positive number of the first call. -/
theorem hedgeWeight_holds : 0 < hedgeWeight 12 ![10] (1 / 2) 0 := by
  have h0 : strike 12 ![10] (Fin.castSucc 0) = 2 := by norm_num [strike, Fin.le_def]
  have h1 : strike 12 ![10] (Fin.succ 0) = 12 := by norm_num [strike, Fin.le_def]
  rw [hedgeWeight, h0, h1, waitQuantile_eq_zero (σ := 1 / 2) (x := 12 / 12) (by norm_num)
    (by norm_num), sub_zero]
  exact waitQuantile_pos (by norm_num) (by norm_num) (by norm_num)

/-- With strikes `90` and `100` it holds none of the first call at `σ = 1/2`. -/
theorem hedgeWeight_fails : ¬ 0 < hedgeWeight 100 ![10] (1 / 2) 0 := by
  have h0 : strike 100 ![10] (Fin.castSucc 0) = 90 := by norm_num [strike, Fin.le_def]
  have h1 : strike 100 ![10] (Fin.succ 0) = 100 := by norm_num [strike, Fin.le_def]
  rw [hedgeWeight, h0, h1, waitQuantile_eq_zero (σ := 1 / 2) (x := 100 / 100) (by norm_num)
    (by norm_num), waitQuantile_eq_zero (σ := 1 / 2) (x := 90 / 100) (by norm_num) (by norm_num)]
  norm_num

/-! ## Continuous time -/

theorem isProfile_holds : IsProfile 100 10 1 linearProfile :=
  isProfile_linear

/-- A constant strike pays no dividend. -/
theorem isProfile_fails : ¬ IsProfile 100 10 1 fun _ => 100 := fun h => by
  have := h.2.2.1
  norm_num at this

theorem continuousMarket_holds : Nonempty (ContinuousMarket (Measure.dirac ()) 1 95) :=
  ⟨constContinuousMarket _ 1 95 (by norm_num)⟩

theorem continuousMarket_fails : ¬ Nonempty (ContinuousMarket (Measure.dirac ()) 1 (-1)) := by
  rintro ⟨M⟩
  have h0 := M.nonneg ⟨0, by norm_num, by norm_num⟩
  have h1 := M.start ⟨0, by norm_num, by norm_num⟩ rfl
  rw [ae_dirac_eq] at h0 h1
  have h2 : (0 : ℝ) ≤ M.F ⟨0, by norm_num, by norm_num⟩ () := h0
  have h3 : M.F ⟨0, by norm_num, by norm_num⟩ () = -1 := h1
  linarith

theorem continuous_isExerciseRule_holds :
    ContinuousMarket.IsExerciseRule (constContinuousMarket (Measure.dirac ()) 1 95 (by norm_num))
      fun _ => ⟨0, by norm_num, by norm_num⟩ :=
  fun _ => .const _

theorem continuous_isExerciseRule_fails :
    ¬ ContinuousMarket.IsExerciseRule
      (constContinuousMarket (Measure.dirac true) 1 95 (by norm_num))
      fun ω => if ω then ⟨0, by norm_num, by norm_num⟩ else ⟨1, by norm_num, by norm_num⟩ := by
  intro h
  have h0 := MeasurableSpace.measurableSet_bot_iff.1 (h ⟨0, by norm_num, by norm_num⟩)
  rcases h0 with h0 | h0
  · have := (Set.ext_iff.1 h0 true).1 (by simp)
    exact this
  · have := (Set.ext_iff.1 h0 false).2 trivial
    have h1 : (1 : ℝ) ≤ 0 := this
    norm_num at h1

theorem continuous_european_holds :
    ContinuousMarket.european (constContinuousMarket (Measure.dirac ()) 1 95 (by norm_num))
      linearProfile ⟨0, by norm_num, by norm_num⟩ = 5 := by
  rw [constContinuousMarket_european]
  norm_num [linearProfile]

theorem continuous_european_fails :
    ContinuousMarket.european (constContinuousMarket (Measure.dirac ()) 1 95 (by norm_num))
      linearProfile ⟨1, by norm_num, by norm_num⟩ ≠ 5 := by
  rw [constContinuousMarket_european]
  norm_num [linearProfile]

theorem continuous_payoff_holds :
    ContinuousMarket.payoff (constContinuousMarket (Measure.dirac ()) 1 95 (by norm_num))
      linearProfile (fun _ => ⟨0, by norm_num, by norm_num⟩) = 5 :=
  continuous_european_holds

theorem continuous_payoff_fails :
    ContinuousMarket.payoff (constContinuousMarket (Measure.dirac ()) 1 95 (by norm_num))
      linearProfile (fun _ => ⟨1, by norm_num, by norm_num⟩) ≠ 5 :=
  continuous_european_fails

theorem continuous_black_holds :
    ContinuousMarket.black (constContinuousMarket (Measure.dirac ()) 1 95 (by norm_num))
      linearProfile = 5 :=
  constContinuousMarket_black _

theorem continuous_black_fails :
    ContinuousMarket.black (constContinuousMarket (Measure.dirac ()) 1 95 (by norm_num))
      linearProfile ≠ 0 := by
  rw [continuous_black_holds]
  norm_num

theorem continuous_american_holds :
    ContinuousMarket.american (constContinuousMarket (Measure.dirac ()) 1 95 (by norm_num))
      linearProfile = 5 :=
  constContinuousMarket_american _

theorem continuous_american_fails :
    ContinuousMarket.american (constContinuousMarket (Measure.dirac ()) 1 95 (by norm_num))
      linearProfile ≠ 6 := by
  rw [continuous_american_holds]
  norm_num

theorem continuousRatioSet_holds : 1 ∈ continuousRatioSet.{0} 105 10 1 linearProfile := by
  have h : (105 : ℝ) - 10 = 95 := by norm_num
  rw [continuousRatioSet, h]
  refine ⟨Unit, inferInstance, Measure.dirac (), constContinuousMarket _ 1 95 (by norm_num),
    ?_, ?_⟩
  · rw [continuous_black_holds]
    norm_num
  · rw [continuous_black_holds, continuous_american_holds]
    norm_num

/-- Prices of calls are not negative. -/
theorem continuousRatioSet_fails : ¬ (-1 ∈ continuousRatioSet.{0} 105 10 1 linearProfile) := by
  rintro ⟨Ω, _, μ, M, hpos, h⟩
  have h1 : 0 ≤ ContinuousMarket.american M linearProfile := by
    refine Real.sSup_nonneg ?_
    rintro _ ⟨τ, -, rfl⟩
    exact integral_nonneg fun _ => le_max_right _ _
  have h2 := div_nonneg h1 hpos.le
  rw [← h] at h2
  norm_num at h2

end AmericanCallSharpCeilingBlackQuotes.Sanity
