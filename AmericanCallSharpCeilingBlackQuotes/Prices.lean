/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallSharpCeilingBlackQuotes.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# First facts about prices

In every market with finitely many exercise dates the value of a rule lies between `0` and the sum
of the European prices, so the American price is a finite supremum. It is at least each European
price, hence every ratio is at least `1`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace AmericanCallSharpCeilingBlackQuotes

universe u

namespace Market

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {F₀ : ℝ}

theorem integrable_call (M : Market.{u} μ n F₀) (j : Fin (n + 2)) (c : ℝ) :
    Integrable (fun ω => max (M.F j ω - c) 0) μ := by
  have := M.prob
  exact ((M.martingale.integrable j).sub (integrable_const c)).pos_part

theorem european_nonneg (M : Market.{u} μ n F₀) (k : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    0 ≤ M.european k i :=
  integral_nonneg fun _ => le_max_right _ _

theorem payoff_nonneg (M : Market.{u} μ n F₀) (k : Fin (n + 1) → ℝ) (τ : Ω → Fin (n + 1)) :
    0 ≤ M.payoff k τ :=
  integral_nonneg fun _ => le_max_right _ _

/-- The bound `A ≤ ∑ E_i` in the proof of Theorem 1(1), for a single rule. -/
theorem payoff_le_sum (M : Market.{u} μ n F₀) (k : Fin (n + 1) → ℝ) (τ : Ω → Fin (n + 1)) :
    M.payoff k τ ≤ ∑ i, M.european k i := by
  unfold payoff european
  rw [← integral_finsetSum _ fun i _ => M.integrable_call i.succ (k i)]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => le_max_right _ _)
    (integrable_finsetSum _ fun i _ => M.integrable_call i.succ (k i)) (ae_of_all _ fun ω => ?_)
  exact Finset.single_le_sum (f := fun i => max (M.F i.succ ω - k i) 0)
    (fun _ _ => le_max_right _ _) (Finset.mem_univ (τ ω))

theorem isExerciseRule_const (M : Market.{u} μ n F₀) (i : Fin (n + 1)) :
    M.IsExerciseRule fun _ => i :=
  fun _ => MeasurableSet.const _

/-- The part of `american_isLUB` about finitely many exercise dates. -/
theorem isLUB_american (M : Market.{u} μ n F₀) (k : Fin (n + 1) → ℝ) :
    IsLUB {x | ∃ τ : Ω → Fin (n + 1), M.IsExerciseRule τ ∧ x = M.payoff k τ} (M.american k) :=
  isLUB_csSup ⟨_, fun _ => 0, M.isExerciseRule_const 0, rfl⟩
    ⟨∑ i, M.european k i, by rintro _ ⟨τ, -, rfl⟩; exact M.payoff_le_sum k τ⟩

theorem european_le_american (M : Market.{u} μ n F₀) (k : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    M.european k i ≤ M.american k :=
  (M.isLUB_american k).1 ⟨fun _ => i, M.isExerciseRule_const i, rfl⟩

theorem black_le_american (M : Market.{u} μ n F₀) (k : Fin (n + 1) → ℝ) :
    M.black k ≤ M.american k :=
  ciSup_le fun i => M.european_le_american k i

theorem european_le_black (M : Market.{u} μ n F₀) (k : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    M.european k i ≤ M.black k :=
  le_ciSup (Set.finite_range _).bddAbove i

/-- The inequality `A ≤ (n + 1) 𝔹` at the start of the proof of Theorem 1(1). -/
theorem american_le_mul_black (M : Market.{u} μ n F₀) (k : Fin (n + 1) → ℝ) :
    M.american k ≤ (n + 1) * M.black k := by
  refine (M.isLUB_american k).2 ?_
  rintro _ ⟨τ, -, rfl⟩
  refine (M.payoff_le_sum k τ).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => M.european_le_black k i).trans_eq ?_
  simp

end Market

theorem one_le_of_mem_ratioSet {K S Δ : ℝ} {n : ℕ} {D : Fin n → ℝ} {r : ℝ}
    (hr : r ∈ ratioSet.{u} K S Δ D) : 1 ≤ r := by
  obtain ⟨Ω, _, μ, M, hpos, rfl⟩ := hr
  exact (one_le_div hpos).2 (M.black_le_american _)

theorem le_of_mem_ratioSet {K S Δ : ℝ} {n : ℕ} {D : Fin n → ℝ} {r : ℝ}
    (hr : r ∈ ratioSet.{u} K S Δ D) : r ≤ n + 1 := by
  obtain ⟨Ω, _, μ, M, hpos, rfl⟩ := hr
  exact (div_le_iff₀ hpos).2 (M.american_le_mul_black _)

end AmericanCallSharpCeilingBlackQuotes
