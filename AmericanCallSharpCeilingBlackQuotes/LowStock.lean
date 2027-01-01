/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallSharpCeilingBlackQuotes.Ladder

/-!
# Out-of-the-money and at-the-money stock

For `S ≤ K` there is a market in which all European prices agree and the American price is their
sum. This is the construction in the proof of Theorem 1(1).
-/

@[expose] public section

open MeasureTheory

namespace AmericanCallSharpCeilingBlackQuotes

section

universe u

/-- The ladders in the proof of Theorem 1(1): type `some i` skips from strike `i` to the next one,
and type `none` ends above the last strike. Type `some i` has the entry `1 / k (i+1)` at date `i`,
type `none` has the entry `1 / (2 k n)` at the last date `n`, and all other entries are `1 / k l`.
-/
noncomputable def skipLadder {n : ℕ} (k : Fin (n + 1) → ℝ) :
    Option (Fin n) → Fin (n + 1) → ℝ
  | some i, l => if l = i.castSucc then 1 / k i.succ else 1 / k l
  | none, l => if l = Fin.last n then 1 / (2 * k l) else 1 / k l

/-- The market in the proof of Theorem 1(1), for arbitrary increasing strikes. The weights are
normalised so that no further type is needed. -/
theorem exists_market_of_le_strike {n : ℕ} {k : Fin (n + 1) → ℝ} (hk : StrictMono k)
    (hk0 : 0 < k 0) {F₀ : ℝ} (hF : 0 < F₀) (hFk : F₀ ≤ k 0) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (M : Market.{u} μ n F₀) (b : ℝ),
      0 < b ∧ (∀ i, M.european k i = b) ∧ (n + 1) * b ≤ M.american k := by
  have hpos : ∀ i, 0 < k i := fun i => hk0.trans_le (hk.monotone (Fin.zero_le i))
  have hD : ∀ i : Fin n, 0 < k i.succ - k i.castSucc := fun i =>
    sub_pos.2 (hk Fin.castSucc_lt_succ)
  set C : ℝ := ∑ i : Fin n, k i.succ / (k i.succ - k i.castSucc) + 2 with hC
  have hC0 : 0 < C := by
    have : 0 ≤ ∑ i : Fin n, k i.succ / (k i.succ - k i.castSucc) :=
      Finset.sum_nonneg fun i _ => (div_pos (hpos _) (hD i)).le
    linarith
  let q : Option (Fin n) → ℝ := fun t =>
    t.elim (2 / C) fun i => k i.succ / (k i.succ - k i.castSucc) / C
  have hz : ∀ t i, k i * skipLadder k t i ≤ 1 := by
    intro t i
    have h1 : k i * (1 / k i) = 1 := mul_one_div_cancel (hpos i).ne'
    rcases t with _ | j
    · simp only [skipLadder]
      split_ifs
      · have : k i * (1 / (2 * k i)) = 1 / 2 := by
          have := (hpos i).ne'
          field_simp
        rw [this]
        norm_num
      · exact h1.le
    · simp only [skipLadder]
      split_ifs with h
      · rw [h, mul_one_div, div_le_one (hpos _)]
        exact (hk Fin.castSucc_lt_succ).le
      · exact h1.le
  have hinv : ∀ {i j}, i ≤ j → 1 / k j ≤ 1 / k i := fun {i j} h =>
    one_div_le_one_div_of_le (hpos i) (hk.monotone h)
  have hdata : Ladder.Data F₀ q (skipLadder k) := by
    refine ⟨hF, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (_ | i)
      · exact (div_pos two_pos hC0).le
      · exact (div_pos (div_pos (hpos _) (hD i)) hC0).le
    · rw [Fintype.sum_option]
      simp only [q, Option.elim]
      rw [← Finset.sum_div, ← add_div, add_comm, ← hC, div_self hC0.ne']
    · intro t
      rw [Fin.antitone_iff_succ_le]
      intro l
      rcases t with _ | i
      · simp only [skipLadder]
        rw [ite_eq_right (Fin.castSucc_lt_last l).ne]
        split_ifs
        · refine one_div_le_one_div_of_le (hpos _) ?_
          have := hk (Fin.castSucc_lt_succ (i := l))
          linarith [hpos l.succ]
        · exact hinv (Fin.castSucc_lt_succ (i := l)).le
      · simp only [skipLadder]
        by_cases h : l = i
        · subst h
          rw [ite_eq_left rfl, ite_eq_right (Fin.castSucc_lt_succ (i := l)).ne']
        · rw [ite_eq_right (c := l.castSucc = i.castSucc) fun h' => h (Fin.castSucc_injective _ h')]
          split_ifs with h2
          · refine hinv ((Fin.castSucc_lt_succ (i := l)).le.trans ?_)
            rw [h2]
            exact (Fin.castSucc_lt_succ (i := i)).le
          · exact hinv (Fin.castSucc_lt_succ (i := l)).le
    · intro t i
      rcases t with _ | j
      · simp only [skipLadder]
        split_ifs
        · exact one_div_pos.2 (by linarith [hpos i])
        · exact one_div_pos.2 (hpos i)
      · simp only [skipLadder]
        split_ifs
        · exact one_div_pos.2 (hpos _)
        · exact one_div_pos.2 (hpos i)
    · have hq : ∑ t, q t = 1 := by
        rw [Fintype.sum_option]
        simp only [q, Option.elim]
        rw [← Finset.sum_div, ← add_div, add_comm, ← hC, div_self hC0.ne']
      have h1 : ∑ t, q t * skipLadder k t 0 ≤ ∑ t, q t * (1 / k 0) := by
        refine Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ ?_
        · rw [le_div_iff₀ hk0, mul_comm]
          exact hz t 0
        · rcases t with _ | i
          · exact (div_pos two_pos hC0).le
          · exact (div_pos (div_pos (hpos _) (hD i)) hC0).le
      rw [← Finset.sum_mul, hq, one_mul] at h1
      calc F₀ * ∑ t, q t * skipLadder k t 0 ≤ F₀ * (1 / k 0) := mul_le_mul_of_nonneg_left h1 hF.le
        _ ≤ 1 := by
            rw [mul_one_div, div_le_one hk0]
            exact hFk
  have hown : ∀ i : Fin n, q (some i) * (1 - k i.castSucc * skipLadder k (some i) i.castSucc) =
      1 / C := by
    intro i
    simp only [q, Option.elim, skipLadder, ite_true]
    have h1 := (hpos i.succ).ne'
    have h2 := (hD i).ne'
    have h3 := hC0.ne'
    field_simp
  have hlast : q none * (1 - k (Fin.last n) * skipLadder k none (Fin.last n)) = 1 / C := by
    simp only [q, Option.elim, skipLadder, ite_true]
    have h1 := (hpos (Fin.last n)).ne'
    have h3 := hC0.ne'
    field_simp
    norm_num
  obtain ⟨Ω, _, _, _, μ, M, hE, hA⟩ := exists_ladder_market.{u} hdata hpos hz
  refine ⟨Ω, _, μ, M, F₀ / C, div_pos hF hC0, fun i => ?_, ?_⟩
  · rw [hE, Fintype.sum_option]
    induction i using Fin.lastCases with
    | last =>
      rw [hlast, Finset.sum_eq_zero]
      · ring
      · intro i _
        simp only [skipLadder]
        rw [ite_eq_right (Fin.castSucc_lt_last i).ne', mul_one_div_cancel (hpos _).ne', sub_self,
          mul_zero]
    | cast l =>
      rw [Finset.sum_eq_single l, hown]
      · simp only [skipLadder]
        rw [ite_eq_right (Fin.castSucc_lt_last l).ne, mul_one_div_cancel (hpos _).ne', sub_self,
          mul_zero]
        ring
      · intro i _ hi
        simp only [skipLadder]
        rw [ite_eq_right fun h' => hi (Fin.castSucc_injective _ h').symm,
          mul_one_div_cancel (hpos _).ne', sub_self, mul_zero]
      · exact fun h => absurd (Finset.mem_univ _) h
  · refine le_trans (le_of_eq ?_) (hA fun t => t.elim (Fin.last n) Fin.castSucc)
    rw [Fintype.sum_option]
    simp only [Option.elim]
    rw [hlast, Finset.sum_congr rfl fun i _ => hown i]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

end

/-- Equal dividends, for the unboundedness in Theorem 1(1) and the supremum in Theorem 1(3). -/
theorem isSchedule_const {Δ : ℝ} (hΔ : 0 < Δ) (n : ℕ) :
    IsSchedule Δ fun _ : Fin (n + 1) => Δ / (n + 1) := by
  refine ⟨Nat.succ_pos n, fun _ => by positivity, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

/-- **Theorem 1(1).** If `S ≤ K`, the worst ratio is `n + 1` for every schedule of `n` dividends, so
no bound independent of the number of dividends exists. -/
theorem worstRatio_of_le_strike.{u} (K S Δ : ℝ) (hΔ : 0 < Δ) (hΔK : Δ < K) (hΔS : Δ < S)
    (hS : S ≤ K) :
    (∀ (n : ℕ) (D : Fin n → ℝ), IsSchedule Δ D →
      IsLUB (ratioSet.{u} K S Δ D) (n + 1) ∧ worstRatio.{u} K S Δ D = n + 1) ∧
    ¬ BddAbove (allRatios.{u} K S Δ) := by
  have key : ∀ (n : ℕ) (D : Fin n → ℝ), IsSchedule Δ D → (n + 1 : ℝ) ∈ ratioSet.{u} K S Δ D := by
    intro n D hD
    have hk0 := strike_zero (K := K) hD
    obtain ⟨Ω, _, μ, M, b, hb, hE, hA⟩ := exists_market_of_le_strike.{u} (strike_strictMono (K := K) hD)
      (by rw [hk0]; linarith) (F₀ := S - Δ) (by linarith) (by rw [hk0]; linarith)
    have hblack : M.black (strike K D) = b := by
      simp only [Market.black, hE, ciSup_const]
    refine ⟨Ω, _, μ, M, hblack ▸ hb, ?_⟩
    rw [hblack, eq_div_iff hb.ne']
    refine le_antisymm hA ?_
    have := M.american_le_mul_black (strike K D)
    rwa [hblack] at this
  have hlub : ∀ (n : ℕ) (D : Fin n → ℝ), IsSchedule Δ D → IsLUB (ratioSet.{u} K S Δ D) (n + 1) :=
    fun n D hD => ⟨fun r hr => le_of_mem_ratioSet hr, fun _ hb => hb (key n D hD)⟩
  refine ⟨fun n D hD => ⟨hlub n D hD, (hlub n D hD).csSup_eq ⟨_, key n D hD⟩⟩, ?_⟩
  rintro ⟨b, hb⟩
  obtain ⟨n, hn⟩ := exists_nat_gt b
  have h1 := hb ⟨n + 1, _, isSchedule_const hΔ n, key (n + 1) _ (isSchedule_const hΔ n)⟩
  push_cast at h1
  linarith

end AmericanCallSharpCeilingBlackQuotes
