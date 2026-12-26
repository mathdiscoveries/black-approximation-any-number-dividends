/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallSharpCeilingBlackQuotes.Prices
public import AmericanCallSharpCeilingBlackQuotes.Waiting
public import Mathlib.Tactic.FinCases

/-!
# Two test markets

Constant prices on an arbitrary probability space, with no information at any time, for finitely
many exercise dates and for continuous time. `Sanity.lean` evaluates the definitions on them.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace AmericanCallSharpCeilingBlackQuotes

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The market with constant price `c ≥ 0` in which nothing is ever learned. -/
def constMarket (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    Market.{u} μ n c where
  prob := inferInstance
  ℱ := ⊥
  F := fun _ _ => c
  martingale := martingale_const _ μ c
  nonneg := fun _ => ae_of_all _ fun _ => hc
  trivial_init := fun s hs => by
    rcases MeasurableSpace.measurableSet_bot_iff.1 hs with h | h <;> simp [h]
  start := ae_of_all _ fun _ => rfl

theorem constMarket_european (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (k : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    (constMarket μ n c hc).european k i = max (c - k i) 0 := by
  simp [Market.european, constMarket]

theorem constMarket_american_eq_black (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) (c : ℝ)
    (hc : 0 ≤ c) (k : Fin (n + 1) → ℝ) :
    (constMarket μ n c hc).american k = (constMarket μ n c hc).black k := by
  refine le_antisymm (((constMarket μ n c hc).isLUB_american k).2 ?_)
    ((constMarket μ n c hc).black_le_american k)
  rintro _ ⟨τ, -, rfl⟩
  refine (integral_mono_of_nonneg (ae_of_all _ fun _ => le_max_right _ _)
    (integrable_const ((constMarket μ n c hc).black k)) (ae_of_all _ fun ω => ?_)).trans_eq
    (by simp)
  have h := (constMarket μ n c hc).european_le_black k (τ ω)
  rwa [constMarket_european] at h

/-- The continuous-time market with constant price `c ≥ 0` in which nothing is ever learned. -/
def constContinuousMarket (μ : Measure Ω) [IsProbabilityMeasure μ] (T c : ℝ) (hc : 0 ≤ c) :
    ContinuousMarket.{u} μ T c where
  prob := inferInstance
  ℱ := ⊥
  F := fun _ _ => c
  martingale := martingale_const _ μ c
  nonneg := fun _ => ae_of_all _ fun _ => hc
  right_continuous := ae_of_all _ fun _ _ => continuousWithinAt_const
  trivial_init := fun t _ s hs => by
    rcases MeasurableSpace.measurableSet_bot_iff.1 hs with h | h <;> simp [h]
  start := fun _ _ => ae_of_all _ fun _ => rfl

theorem constContinuousMarket_european (μ : Measure Ω) [IsProbabilityMeasure μ] (T c : ℝ)
    (hc : 0 ≤ c) (k : ℝ → ℝ) (t : Set.Icc (0 : ℝ) T) :
    (constContinuousMarket μ T c hc).european k t = max (c - k t) 0 := by
  simp [ContinuousMarket.european, constContinuousMarket]

/-- The strikes `90 + 10 t` on `[0, 1]`. -/
def linearProfile (t : ℝ) : ℝ := 90 + 10 * t

theorem isGreatest_linearProfile (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsGreatest (Set.range ((constContinuousMarket μ 1 95 (by norm_num)).european linearProfile))
      5 := by
  refine ⟨⟨⟨0, by norm_num, by norm_num⟩, ?_⟩, ?_⟩
  · rw [constContinuousMarket_european]
    norm_num [linearProfile]
  · rintro _ ⟨t, rfl⟩
    rw [constContinuousMarket_european]
    have := t.2.1
    refine max_le ?_ (by norm_num)
    simp only [linearProfile]
    linarith

theorem constContinuousMarket_black (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (constContinuousMarket μ 1 95 (by norm_num)).black linearProfile = 5 :=
  (isGreatest_linearProfile μ).csSup_eq

theorem constContinuousMarket_american (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (constContinuousMarket μ 1 95 (by norm_num)).american linearProfile = 5 := by
  refine IsGreatest.csSup_eq ⟨⟨fun _ => ⟨0, by norm_num, by norm_num⟩, fun _ => .const _, ?_⟩, ?_⟩
  · simp [ContinuousMarket.payoff, constContinuousMarket, linearProfile]
    norm_num
  · rintro _ ⟨τ, -, rfl⟩
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => le_max_right _ _)
      (integrable_const (5 : ℝ)) (ae_of_all _ fun ω => ?_)).trans_eq (by simp)
    have := (τ ω).2.1
    refine max_le ?_ (by norm_num)
    simp only [linearProfile, constContinuousMarket]
    linarith

end AmericanCallSharpCeilingBlackQuotes
