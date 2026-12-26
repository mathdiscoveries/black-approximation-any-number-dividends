/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallSharpCeilingBlackQuotes.Bracket
public import AmericanCallSharpCeilingBlackQuotes.Continuous
public import AmericanCallSharpCeilingBlackQuotes.Numerics
public import AmericanCallSharpCeilingBlackQuotes.Queue

/-!
# The best constant that does not depend on the number of dividends

The main theorem combines three things: when the ratio is bounded over all numbers of dividends and
its least upper bound (from Theorem 1), the description of the constant by the queue, and the example
with stock `105`, strike `100` and total dividends `10`. The other parts of Theorem 1, which concern
single schedules and sequences of schedules, are in `LowStock.lean` and `Worst.lean`.
-/

@[expose] public section

open MeasureTheory

namespace AmericanCallSharpCeilingBlackQuotes

/-- **The best constant that does not depend on the number of dividends.** For strike `K`, total
dividend `0 < Δ < K` and stock price `S > Δ`:

* the ratio of the American price to Black's approximation is bounded, over every number of
  dividends, every schedule with total `Δ` and every market, exactly when `S > K`;
* for `S > K` its least upper bound is `M = 1 + min_{0 ≤ σ < 1} [a (1 - σ) + q_σ(p)]`, with
  `a = (K - Δ)/(S - K)` and `p = 1 - Δ/K`, and the minimum is attained;
* here `q_σ(x)` is, for `0 < x ≤ 1`, the least `t ≥ 0` that the stationary waiting time exceeds with
  probability at most `x`, in the single-server queue with Poisson arrivals at rate `1` and service
  time `σ`: `waitingLaw σ` is the only stationary law of that queue;
* for stock `105`, strike `100` and total dividends `10`, the constant is `2 + ln 1.8`, about
  `2.59`. -/
theorem uniform_black_constant.{u} :
    (∀ K S Δ : ℝ, 0 < Δ → Δ < K → Δ < S →
      (BddAbove (allRatios.{u} K S Δ) ↔ K < S) ∧
      (K < S → IsLUB (allRatios.{u} K S Δ) (sharpConst K S Δ) ∧
        ∃ σ ∈ Set.Ico (0 : ℝ) 1,
          sharpConst K S Δ = 1 + ((K - Δ) / (S - K) * (1 - σ) + waitQuantile σ (1 - Δ / K)) ∧
          ∀ σ' ∈ Set.Ico (0 : ℝ) 1, sharpConst K S Δ ≤
            1 + ((K - Δ) / (S - K) * (1 - σ') + waitQuantile σ' (1 - Δ / K)))) ∧
    (∀ σ ∈ Set.Ico (0 : ℝ) 1,
      IsProbabilityMeasure (waitingLaw σ) ∧
      (∀ π : Measure ℝ, IsProbabilityMeasure π → (nextWait σ π = π ↔ π = waitingLaw σ)) ∧
      ∀ x ∈ Set.Ioc (0 : ℝ) 1,
        IsLeast {t | 0 ≤ t ∧ (waitingLaw σ).real (Set.Ioi t) ≤ x} (waitQuantile σ x)) ∧
    sharpConst 100 105 10 = 2 + Real.log 1.8 ∧ |sharpConst 100 105 10 - 2.59| < 0.005 := by
  refine ⟨fun K S Δ hΔ hΔK hΔS => ⟨⟨fun h => ?_, fun hS => ?_⟩, fun hS => ?_⟩,
    fun σ hσ => ⟨isProbabilityMeasure_waitingLaw hσ, (waitingLaw_unique_stationary σ hσ).2,
      fun x hx => waitQuantile_isLeast σ x hσ hx⟩, sharpConst_105, ?_⟩
  · by_contra hS
    exact (worstRatio_of_le_strike.{u} K S Δ hΔ hΔK hΔS (not_lt.1 hS)).2 h
  · exact ⟨_, (worstRatio_tendsto_sharpConst.{u} K S Δ hΔ hΔK hS).2.1⟩
  · refine ⟨(worstRatio_tendsto_sharpConst.{u} K S Δ hΔ hΔK hS).2, ?_⟩
    obtain ⟨σ, hσ, h⟩ := (sharpConst_isLeast K S Δ hΔ hΔK hS).1
    unfold sharpBracket at h
    exact ⟨σ, hσ, by linarith, fun σ' hσ' => sharpConst_le hΔK hS hσ'⟩
  · rw [sharpConst_105, abs_lt]
    have h1 := log_bounds.1
    have h2 := log_bounds.2
    norm_num at h1 h2 ⊢
    constructor <;> linarith

end AmericanCallSharpCeilingBlackQuotes
