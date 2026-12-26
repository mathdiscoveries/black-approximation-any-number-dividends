/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallSharpCeilingBlackQuotes.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Fin.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Strikes and hedge weights

A hedge holds `s` units of stock, `1 - s` calls of the last date and `w l` calls of each earlier
date `l`. This file fixes the covering condition (H) of the written proof and collects sums of
weights from a date onwards.
-/

@[expose] public section

namespace AmericanCallSharpCeilingBlackQuotes

/-- The sum of the weights `w l` over the dates `l` from `i` onwards, without the last date. In the
written proof this is the partial sum `T_i`. -/
noncomputable def tailSum {n : ℕ} (w : Fin n → ℝ) (i : Fin (n + 1)) : ℝ :=
  ∑ l : Fin n with i ≤ l.castSucc, w l

/-- The covering condition (H) of the written proof, with `s ≥ 0` and `w ≥ 0`. -/
structure IsHedge {n : ℕ} (k : Fin (n + 1) → ℝ) (s : ℝ) (w : Fin n → ℝ) : Prop where
  s_nonneg : 0 ≤ s
  w_nonneg : ∀ l, 0 ≤ w l
  cover : ∀ i j : Fin (n + 1), i < j → k j - k i ≤ s * k j +
    ∑ l : Fin n with i ≤ l.castSucc ∧ l.castSucc < j, (k j - k l.castSucc) * w l

theorem tailSum_last {n : ℕ} (w : Fin n → ℝ) : tailSum w (Fin.last n) = 0 := by
  unfold tailSum
  rw [Finset.filter_false_of_mem, Finset.sum_empty]
  intro l _ h
  exact absurd (Fin.castSucc_lt_last l) (not_lt.mpr h)

theorem tailSum_castSucc {n : ℕ} (w : Fin n → ℝ) (i : Fin n) :
    tailSum w i.castSucc = w i + tailSum w i.succ := by
  unfold tailSum
  have h : (Finset.univ.filter fun l : Fin n => i.castSucc ≤ l.castSucc) =
      insert i (Finset.univ.filter fun l : Fin n => i.succ ≤ l.castSucc) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.le_def,
      Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
    omega
  rw [h, Finset.sum_insert]
  simp [Fin.le_def]

theorem tailSum_zero {n : ℕ} (w : Fin n → ℝ) : tailSum w 0 = ∑ l, w l := by
  unfold tailSum
  rw [Finset.filter_true_of_mem]
  intro l _
  exact Fin.zero_le _

theorem tailSum_nonneg {n : ℕ} {w : Fin n → ℝ} (hw : ∀ l, 0 ≤ w l) (i : Fin (n + 1)) :
    0 ≤ tailSum w i :=
  Finset.sum_nonneg fun l _ => hw l

/-- Telescoping. -/
theorem tailSum_sub {n : ℕ} (k : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    tailSum (fun l : Fin n => k l.succ - k l.castSucc) i = k (Fin.last n) - k i := by
  induction i using Fin.reverseInduction with
  | last => rw [tailSum_last, sub_self]
  | cast i ih =>
    rw [tailSum_castSucc, ih]
    ring

/-! ## Strikes of a dividend schedule -/

theorem strike_eq {n : ℕ} (K : ℝ) (D : Fin n → ℝ) (i : Fin (n + 1)) :
    strike K D i = K - tailSum D i := by
  rw [strike, tailSum, Finset.sum_filter]

theorem strike_last {n : ℕ} (K : ℝ) (D : Fin n → ℝ) : strike K D (Fin.last n) = K := by
  rw [strike_eq, tailSum_last, sub_zero]

theorem strike_zero {n : ℕ} {K Δ : ℝ} {D : Fin n → ℝ} (hD : IsSchedule Δ D) :
    strike K D 0 = K - Δ := by
  rw [strike_eq, tailSum_zero, hD.2.2]

theorem strike_succ_sub {n : ℕ} (K : ℝ) (D : Fin n → ℝ) (i : Fin n) :
    strike K D i.succ - strike K D i.castSucc = D i := by
  rw [strike_eq, strike_eq, tailSum_castSucc]
  ring

theorem strike_strictMono {n : ℕ} {K Δ : ℝ} {D : Fin n → ℝ} (hD : IsSchedule Δ D) :
    StrictMono (strike K D) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  have := strike_succ_sub K D i
  linarith [hD.2.1 i]

end AmericanCallSharpCeilingBlackQuotes
