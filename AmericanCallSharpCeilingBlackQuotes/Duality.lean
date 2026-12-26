/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallSharpCeilingBlackQuotes.Defs
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-!
# Farkas' lemma and duality for finite linear programs

Linear programming duality in the form used for (3.2) of the written proof: if every feasible point
has value at most `V`, and only value at most `0` is possible along recession directions, then some
feasible point of the dual program costs at most `V`. The proof is an induction over the
constraints.
-/

@[expose] public section

namespace AmericanCallSharpCeilingBlackQuotes

/-- Farkas' lemma for finitely many linear functionals, by induction on their number. It is the
separation step behind (3.2). -/
theorem farkas {W ι : Type*} [AddCommGroup W] [Module ℝ W] [DecidableEq ι] (t : Finset ι) :
    ∀ (a : ι → W →ₗ[ℝ] ℝ) (b : W →ₗ[ℝ] ℝ), (∀ x, (∀ i ∈ t, a i x ≤ 0) → b x ≤ 0) →
      ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ ∀ x, b x = ∑ i ∈ t, c i * a i x := by
  induction t using Finset.induction_on with
  | empty =>
    intro a b h
    refine ⟨fun _ => 0, fun _ => le_rfl, fun x => ?_⟩
    have h1 := h x (by simp)
    have h2 := h (-x) (by simp)
    rw [map_neg] at h2
    rw [Finset.sum_empty]
    linarith
  | insert m t hm ih =>
    intro a b h
    by_cases h0 : ∀ x, (∀ i ∈ t, a i x ≤ 0) → b x ≤ 0
    · obtain ⟨c, hc, hb⟩ := ih a b h0
      refine ⟨fun i => if i = m then 0 else c i, fun i => ?_, fun x => ?_⟩
      · dsimp only
        split_ifs
        · exact le_rfl
        · exact hc i
      · rw [Finset.sum_insert hm, hb x]
        simp only [ite_true, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [ite_eq_right (ne_of_mem_of_not_mem hi hm)]
    · push Not at h0
      obtain ⟨y, hy, hby⟩ := h0
      have hmy : 0 < a m y := by
        by_contra hcon
        refine absurd (h y ?_) (not_le.mpr hby)
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact not_lt.mp hcon
        · exact hy i hi
      obtain ⟨c, hc, hb⟩ := ih (fun i => a i - (a i y / a m y) • a m)
        (b - (b y / a m y) • a m) (fun x hx => by
          have key := h (x - (a m x / a m y) • y) (fun i hi => by
            rcases Finset.mem_insert.mp hi with rfl | hi
            · rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hmy.ne', sub_self]
            · have := hx i hi
              simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at this
              rw [map_sub, map_smul, smul_eq_mul]
              calc _ = a i x - a i y / a m y * a m x := by ring
                _ ≤ 0 := this)
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
          rw [map_sub, map_smul, smul_eq_mul] at key
          calc _ = b x - a m x / a m y * b y := by ring
            _ ≤ 0 := key)
      refine ⟨fun i => if i = m then b y / a m y - ∑ i ∈ t, c i * (a i y / a m y) else c i,
        fun i => ?_, fun x => ?_⟩
      · dsimp only
        split_ifs
        · have h1 : ∑ i ∈ t, c i * (a i y / a m y) ≤ 0 :=
            Finset.sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (hc i)
              (div_nonpos_of_nonpos_of_nonneg (hy i hi) hmy.le)
          have h2 : 0 < b y / a m y := div_pos hby hmy
          linarith
        · exact hc i
      · have h1 := hb x
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h1
        rw [Finset.sum_insert hm]
        simp only [ite_true]
        have h2 : ∑ i ∈ t, (if i = m then b y / a m y - ∑ i ∈ t, c i * (a i y / a m y) else c i) *
            a i x = ∑ i ∈ t, c i * a i x :=
          Finset.sum_congr rfl fun i hi => by rw [ite_eq_right (ne_of_mem_of_not_mem hi hm)]
        rw [h2]
        have h3 : ∑ i ∈ t, c i * (a i x - a i y / a m y * a m x) =
            ∑ i ∈ t, c i * a i x - (∑ i ∈ t, c i * (a i y / a m y)) * a m x := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [h3] at h1
        linarith

/-- Duality for a finite program `max c x` over `x ≥ 0`, `A x ≤ b`, as used for (3.2). The
hypothesis `h0` replaces boundedness of the feasible set. -/
theorem exists_dual {J R : Type*} [Fintype J] [Fintype R] [DecidableEq J] [DecidableEq R]
    (A : R → J → ℝ) (b : R → ℝ) (c : J → ℝ) (V : ℝ)
    (h1 : ∀ x : J → ℝ, (∀ j, 0 ≤ x j) → (∀ r, ∑ j, A r j * x j ≤ b r) → ∑ j, c j * x j ≤ V)
    (h0 : ∀ x : J → ℝ, (∀ j, 0 ≤ x j) → (∀ r, ∑ j, A r j * x j ≤ 0) → ∑ j, c j * x j ≤ 0) :
    ∃ y : R → ℝ, (∀ r, 0 ≤ y r) ∧ (∀ j, c j ≤ ∑ r, y r * A r j) ∧ ∑ r, y r * b r ≤ V := by
  let L : (J → ℝ) → ((J → ℝ) × ℝ →ₗ[ℝ] ℝ) := fun d =>
    ∑ j, d j • (LinearMap.proj j ∘ₗ LinearMap.fst ℝ (J → ℝ) ℝ)
  have hL : ∀ d x, L d x = ∑ j, d j * x.1 j := fun d x => by
    simp [L, LinearMap.sum_apply]
  let a : (J ⊕ Unit) ⊕ R → ((J → ℝ) × ℝ →ₗ[ℝ] ℝ) := fun i => match i with
    | .inl (.inl j) => -(LinearMap.proj j ∘ₗ LinearMap.fst ℝ (J → ℝ) ℝ)
    | .inl (.inr _) => -LinearMap.snd ℝ (J → ℝ) ℝ
    | .inr r => L (A r) - b r • LinearMap.snd ℝ (J → ℝ) ℝ
  obtain ⟨y, hy, hb⟩ := farkas Finset.univ a (L c - V • LinearMap.snd ℝ (J → ℝ) ℝ) (by
    rintro ⟨x, t⟩ hx
    have hx1 : ∀ j, 0 ≤ x j := fun j => by simpa [a] using hx (.inl (.inl j)) (Finset.mem_univ _)
    have ht : 0 ≤ t := by simpa [a] using hx (.inl (.inr ())) (Finset.mem_univ _)
    have hr : ∀ r, ∑ j, A r j * x j ≤ b r * t := fun r => by
      have := hx (.inr r) (Finset.mem_univ _)
      simp only [a, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.snd_apply, smul_eq_mul,
        hL] at this
      linarith
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.snd_apply, smul_eq_mul, hL]
    rcases ht.eq_or_lt with rfl | ht
    · have := h0 x hx1 (fun r => by simpa using hr r)
      linarith
    · have := h1 (fun j => x j / t) (fun j => div_nonneg (hx1 j) ht.le) (fun r => by
        have e : ∑ j, A r j * (x j / t) = (∑ j, A r j * x j) / t := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [e, div_le_iff₀ ht]
        exact hr r)
      have e : ∑ j, c j * (x j / t) = (∑ j, c j * x j) / t := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e, div_le_iff₀ ht] at this
      linarith)
  refine ⟨fun r => y (.inr r), fun r => hy _, fun j => ?_, ?_⟩
  · have h := hb (Pi.single j 1, 0)
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.snd_apply, smul_eq_mul, hL,
      Fintype.sum_sum_type, a, LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.proj_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, sub_zero, neg_zero, Finset.sum_const_zero, add_zero] at h
    have h2 : ∑ x, y (.inl (.inl x)) * -(if x = j then (1 : ℝ) else 0) = -y (.inl (.inl j)) := by
      simp
    rw [h2] at h
    linarith [hy (.inl (.inl j))]
  · have h := hb (0, 1)
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.snd_apply, smul_eq_mul, hL,
      Fintype.sum_sum_type, a, LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.proj_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, mul_one, zero_sub,
      neg_zero, zero_add, Finset.univ_unique, Finset.sum_singleton, mul_neg,
      Finset.sum_neg_distrib] at h
    have := hy (.inl (.inr default))
    linarith

end AmericanCallSharpCeilingBlackQuotes
