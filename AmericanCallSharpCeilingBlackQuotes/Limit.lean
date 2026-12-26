/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallSharpCeilingBlackQuotes.Hedge

/-!
# Hedges for many small dividends

Every hedge costs at least the minimum in the definition of `M`, up to an error proportional to the
largest gap between strikes. The step function of partial sums satisfies the inequality of Lemma 3
with a slightly smaller service time, so Lemma 3 applies directly. This replaces the compactness
argument (Helly's theorem) in the proofs of Proposition 8 and Theorem 1(3).
-/

@[expose] public section

open MeasureTheory

namespace AmericanCallSharpCeilingBlackQuotes

/-- The area under one step. -/
theorem integral_step {κ κ' c : ℝ} (h : κ ≤ κ') (hc : κ ≤ c) :
    ∫ m in κ..κ', (1 - if m ≤ c then (1 : ℝ) else 0) = max (κ' - c) 0 := by
  have hanti : Antitone fun m : ℝ => if m ≤ c then (1 : ℝ) else 0 := by
    intro a b hab
    dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hab.trans h1) h2
    · exact zero_le_one
    · exact le_rfl
  have hi : ∀ a b, IntervalIntegrable (fun m : ℝ => 1 - if m ≤ c then (1 : ℝ) else 0) volume a b :=
    fun a b => intervalIntegrable_const.sub hanti.intervalIntegrable
  have h0 : ∀ b, κ ≤ b → b ≤ c → ∫ m in κ..b, (1 - if m ≤ c then (1 : ℝ) else 0) = 0 := by
    intro b hb hbc
    rw [intervalIntegral.integral_of_le hb]
    refine setIntegral_eq_zero_of_forall_eq_zero fun m hm => ?_
    rw [ite_eq_left (hm.2.trans hbc), sub_self]
  rcases le_total κ' c with h1 | h1
  · rw [h0 κ' h h1, max_eq_right (by linarith)]
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hi κ c) (hi c κ'), h0 c hc le_rfl,
      zero_add, max_eq_left (by linarith), intervalIntegral.integral_of_le h1,
      setIntegral_congr_fun (g := fun _ => (1 : ℝ)) measurableSet_Ioc fun m hm => by
        simp only [ite_eq_right (not_le.2 hm.1), sub_zero]]
    simp [h1]

/-- The lower bound for the cost of a hedge, with `δ` a bound for the gaps between strikes and for
the distance of the first strike from `p`, all relative to the last strike. -/
theorem sInf_bracket_le_cost {n : ℕ} {k : Fin (n + 1) → ℝ} (hk : Monotone k) (hk0 : 0 < k 0)
    {s : ℝ} {w : Fin n → ℝ} (hw : IsHedge k s w) {a p δ : ℝ} (ha : 0 < a)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ) (h0 : k 0 / k (Fin.last n) ≤ p + δ)
    (hmesh : ∀ l : Fin n, k l.succ / k (Fin.last n) ≤ k l.castSucc / k (Fin.last n) + δ) :
    sInf (bracket a p '' Set.Ico 0 1) - a * (δ / p) ≤ a * s + ∑ l, w l := by
  have hK : 0 < k (Fin.last n) := hk0.trans_le (hk (Fin.zero_le _))
  have hbdd := bracket_bddBelow ha.le p
  have hW : 0 ≤ ∑ l, w l := Finset.sum_nonneg fun l _ => hw.w_nonneg l
  have hle0 : sInf (bracket a p '' Set.Ico 0 1) ≤ a := by
    refine csInf_le hbdd ⟨0, by norm_num, ?_⟩
    rw [bracket, waitQuantile_eq_zero (by norm_num) hp.1.le]
    ring
  have hδp : 0 < δ / p := div_pos hδ hp.1
  have haδ : 0 < a * (δ / p) := mul_pos ha hδp
  rcases lt_or_ge (1 - s - δ / p) 0 with hσ | hσ
  · have := mul_le_mul_of_nonneg_left (show 1 - δ / p ≤ s by linarith) ha.le
    linarith
  have hs0 := hw.s_nonneg
  set σ := 1 - s - δ / p with hσdef
  have hσ' : σ ∈ Set.Ico (0 : ℝ) 1 := ⟨hσ, by linarith⟩
  set c : Fin (n + 1) → ℝ := fun i => k i / k (Fin.last n) with hc
  have hcm : Monotone c := fun x y hxy => div_le_div_of_nonneg_right (hk hxy) hK.le
  have hclast : c (Fin.last n) = 1 := div_self hK.ne'
  let Q : ℝ → ℝ := fun κ => ∑ l : Fin n, w l * if κ ≤ c l.castSucc then (1 : ℝ) else 0
  have hstep : ∀ l : Fin n, Antitone fun κ : ℝ => if κ ≤ c l.castSucc then (1 : ℝ) else 0 := by
    intro l x y hxy
    dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hxy.trans h1) h2
    · exact zero_le_one
    · exact le_rfl
  have hQanti : Antitone Q := fun x y hxy => Finset.sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_left (hstep l hxy) (hw.w_nonneg l)
  have hQ0 : ∀ κ, 0 ≤ Q κ := fun κ => Finset.sum_nonneg fun l _ =>
    mul_nonneg (hw.w_nonneg l) (by split_ifs <;> norm_num)
  have harea : ∀ κ ∈ Set.Icc p 1, ∀ κ' ∈ Set.Icc p 1, κ < κ' →
      σ * κ' - κ ≤ ∫ m in κ..κ', (Q κ - Q m) := by
    intro κ hκ κ' hκ' hlt
    -- the first strike that is at least `κ`
    obtain ⟨i, hi, hmin⟩ : ∃ i, κ ≤ c i ∧ ∀ j, κ ≤ c j → i ≤ j := by
      have hne : (Finset.univ.filter fun i => κ ≤ c i).Nonempty :=
        ⟨Fin.last n, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hclast]; exact hκ.2⟩⟩
      refine ⟨_, (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2, fun j hj => ?_⟩
      exact Finset.min'_le _ j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)
    have hci : c i ≤ κ + δ := by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · linarith [hκ.1, h0]
      · have h1 : c j.castSucc < κ := by
          by_contra hcon
          exact absurd (hmin _ (not_lt.1 hcon)) (not_le.2 Fin.castSucc_lt_succ)
        linarith [hmesh j]
    have hiff : ∀ l : Fin n, κ ≤ c l.castSucc ↔ i ≤ l.castSucc := fun l =>
      ⟨hmin _, fun h => hi.trans (hcm h)⟩
    have hint : ∫ m in κ..κ', (Q κ - Q m) =
        ∑ l : Fin n with i ≤ l.castSucc, w l * max (κ' - c l.castSucc) 0 := by
      have e1 : ∀ m ∈ Set.uIcc κ κ', Q κ - Q m = ∑ l : Fin n with i ≤ l.castSucc,
          w l * (1 - if m ≤ c l.castSucc then (1 : ℝ) else 0) := by
        intro m hm
        rw [Set.uIcc_of_le hlt.le] at hm
        rw [Finset.sum_filter]
        simp only [Q]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        by_cases h : i ≤ l.castSucc
        · rw [ite_eq_left ((hiff l).2 h), ite_eq_left h]
          ring
        · have h2 : ¬ κ ≤ c l.castSucc := fun h' => h ((hiff l).1 h')
          rw [ite_eq_right h2, ite_eq_right h, ite_eq_right fun h' => h2 (hm.1.trans h')]
          ring
      rw [intervalIntegral.integral_congr e1, intervalIntegral.integral_finsetSum fun l _ =>
        (intervalIntegrable_const.sub (hstep l).intervalIntegrable).const_mul _]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [intervalIntegral.integral_const_mul, integral_step hlt.le ((hiff l).2 (Finset.mem_filter.1 hl).2)]
    have hcov := hw.covers hk hk0 (by linarith) i (x := k (Fin.last n) * κ')
      (mul_nonneg hK.le (hp.1.le.trans hκ'.1))
    have hscale : ∀ j, k (Fin.last n) * κ' - k j = k (Fin.last n) * (κ' - c j) := by
      intro j
      rw [mul_sub, hc, mul_div_cancel₀ _ hK.ne']
    have hmax : ∀ j, max (k (Fin.last n) * κ' - k j) 0 = k (Fin.last n) * max (κ' - c j) 0 := by
      intro j
      rw [hscale, mul_max_of_nonneg _ _ hK.le, mul_zero]
    rw [hmax, hmax, hclast, max_eq_right (show κ' - 1 ≤ 0 by linarith [hκ'.2]),
      Finset.sum_congr rfl fun l _ => by rw [hmax, mul_left_comm], ← Finset.mul_sum, ← hint] at hcov
    have h1 : k (Fin.last n) * (κ' - c i) ≤ k (Fin.last n) * (s * κ' + ∫ m in κ..κ', (Q κ - Q m)) := by
      have := mul_le_mul_of_nonneg_left (le_max_left (κ' - c i) 0) hK.le
      linarith
    have h2 := le_of_mul_le_mul_left h1 hK
    have h3 : δ ≤ δ / p * κ' := by
      calc δ = δ / p * p := (div_mul_cancel₀ _ hp.1.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hκ'.1 hδp.le
    have h4 : σ * κ' = κ' - s * κ' - δ / p * κ' := by
      rw [hσdef]
      ring
    linarith
  have hfin := waitQuantile_le_of_area hσ' hp.1 (hQanti.antitoneOn _) (fun κ _ => hQ0 κ) harea p
    ⟨le_rfl, hp.2.le⟩
  have hQW : Q p ≤ ∑ l, w l := Finset.sum_le_sum fun l _ => by
    refine mul_le_of_le_one_right (hw.w_nonneg l) ?_
    split_ifs <;> norm_num
  have h1 := csInf_le hbdd ⟨σ, hσ', rfl⟩
  have h2 : bracket a p σ = a * s + a * (δ / p) + waitQuantile σ p := by
    rw [bracket, hσdef]
    ring
  linarith

end AmericanCallSharpCeilingBlackQuotes
