/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallSharpCeilingBlackQuotes.Limit
public import AmericanCallSharpCeilingBlackQuotes.LowStock
public import AmericanCallSharpCeilingBlackQuotes.Primal

/-!
# Theorem 1 for stock above the strike

The bound of Theorem 1(2), the limit of Theorem 1(3) and the dichotomy of Theorem 1(4).
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace AmericanCallSharpCeilingBlackQuotes

section

universe u

variable {K S Δ : ℝ} {n : ℕ} {D : Fin n → ℝ}

theorem strike_zero_pos (hD : IsSchedule Δ D) (hΔK : Δ < K) : 0 < strike K D 0 := by
  rw [strike_zero hD]
  linarith

theorem strike_ratio (hD : IsSchedule Δ D) (hK : 0 < K) :
    strike K D 0 / strike K D (Fin.last n) = 1 - Δ / K := by
  rw [strike_zero hD, strike_last]
  field_simp

theorem strike_slope (hD : IsSchedule Δ D) :
    strike K D 0 / (S - Δ - strike K D 0) = (K - Δ) / (S - K) := by
  rw [strike_zero hD]
  congr 1
  ring

theorem sub_le_black {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    (M : Market.{u} μ n (S - Δ)) (hD : IsSchedule Δ D) : S - K ≤ M.black (strike K D) := by
  refine le_trans (le_of_eq ?_) ((M.sub_le_european (strike K D) 0).trans (M.european_le_black _ 0))
  rw [strike_zero hD]
  ring

/-- The bound with the infimum over all service times. -/
theorem american_le_sharpConst (hΔ : 0 < Δ) (hΔK : Δ < K) (hS : K < S) (hD : IsSchedule Δ D)
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} (M : Market.{u} μ n (S - Δ)) :
    M.american (strike K D) ≤ sharpConst K S Δ * M.black (strike K D) := by
  have hK : 0 < K := hΔ.trans hΔK
  obtain ⟨σ, hσ, h⟩ := (sharpConst_isLeast K S Δ hΔ hΔK hS).1
  have h1 := M.american_le_bracket (strike_strictMono hD).monotone (strike_zero_pos hD hΔK)
    (by rw [strike_zero hD]; linarith) hσ (M.european_le_black (strike K D))
  rw [strike_slope hD, strike_ratio hD hK] at h1
  have h2 : bracket ((K - Δ) / (S - K)) (1 - Δ / K) σ = sharpConst K S Δ - 1 := h
  rwa [h2, add_sub_cancel] at h1

theorem ratioSet_nonempty (hΔK : Δ < K) (hS : K < S) (hD : IsSchedule Δ D) :
    (ratioSet.{u} K S Δ D).Nonempty := by
  obtain ⟨Ω, _, μ, M, -⟩ := exists_market_of_cost.{u} (strike_strictMono (K := K) hD)
    (strike_zero_pos hD hΔK) (F₀ := S - Δ) (by rw [strike_zero hD]; linarith) (V := 0)
    (fun s w hw => add_nonneg (mul_nonneg (div_nonneg (strike_zero_pos hD hΔK).le
      (by rw [strike_zero hD]; linarith)) hw.s_nonneg) (Finset.sum_nonneg fun l _ => hw.w_nonneg l))
    (ε := 1 / 2) (by norm_num)
  exact ⟨_, Ω, _, μ, M, (sub_pos.2 hS).trans_le (sub_le_black M hD), rfl⟩

theorem isLUB_worstRatio (hΔK : Δ < K) (hS : K < S) (hD : IsSchedule Δ D) :
    IsLUB (ratioSet.{u} K S Δ D) (worstRatio.{u} K S Δ D) :=
  isLUB_csSup (ratioSet_nonempty hΔK hS hD) ⟨n + 1, fun _ hr => le_of_mem_ratioSet hr⟩

theorem worstRatio_le_sharpConst (hΔ : 0 < Δ) (hΔK : Δ < K) (hS : K < S) (hD : IsSchedule Δ D) :
    worstRatio.{u} K S Δ D ≤ sharpConst K S Δ := by
  refine (isLUB_worstRatio hΔK hS hD).2 ?_
  rintro _ ⟨Ω, _, μ, M, hpos, rfl⟩
  exact (div_le_iff₀ hpos).2 (american_le_sharpConst hΔ hΔK hS hD M)

/-- Proposition 7, direction "≤": every hedge bounds the worst ratio. -/
theorem worstRatio_le_of_hedge (hΔK : Δ < K) (hS : K < S) (hD : IsSchedule Δ D) {s : ℝ}
    {w : Fin n → ℝ} (hw : IsHedge (strike K D) s w) (hs1 : s ≤ 1) :
    worstRatio.{u} K S Δ D ≤ 1 + ((K - Δ) / (S - K) * s + ∑ l, w l) := by
  refine (isLUB_worstRatio hΔK hS hD).2 ?_
  rintro _ ⟨Ω, _, μ, M, hpos, rfl⟩
  have h := M.american_le_of_hedge (strike_strictMono hD).monotone (strike_zero_pos hD hΔK)
    (by rw [strike_zero hD]; linarith) hw hs1 (M.european_le_black (strike K D))
  rw [strike_slope hD] at h
  exact (div_le_iff₀ hpos).2 h

/-- Proposition 7, direction "≥": a common lower bound for the cost of all hedges bounds the worst
ratio from below. -/
theorem le_worstRatio (hΔK : Δ < K) (hS : K < S) (hD : IsSchedule Δ D) {V : ℝ}
    (hV : ∀ (s : ℝ) (w : Fin n → ℝ), IsHedge (strike K D) s w →
      V ≤ (K - Δ) / (S - K) * s + ∑ l, w l) : 1 + V ≤ worstRatio.{u} K S Δ D := by
  have hB : 0 < S - K := sub_pos.2 hS
  have key : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, (1 - ε) * (1 + V) ≤ worstRatio.{u} K S Δ D := by
    intro ε hε
    obtain ⟨Ω, _, μ, M, hE, hA⟩ := exists_market_of_cost.{u} (strike_strictMono (K := K) hD)
      (strike_zero_pos hD hΔK) (F₀ := S - Δ) (by rw [strike_zero hD]; linarith) (V := V)
      (fun s w hw => by rw [strike_slope hD]; exact hV s w hw) hε
    have hBeq : S - Δ - strike K D 0 = S - K := by
      rw [strike_zero hD]
      ring
    rw [hBeq] at hA hE
    have hblack : M.black (strike K D) = S - K :=
      le_antisymm (ciSup_le fun i => (hE i).le) (sub_le_black M hD)
    refine le_trans ?_ ((isLUB_worstRatio.{u} hΔK hS hD).1 ⟨Ω, _, μ, M, hblack ▸ hB, rfl⟩)
    rw [hblack, le_div_iff₀ hB]
    linarith
  have hlim : Tendsto (fun ε : ℝ => (1 - ε) * (1 + V)) (𝓝[>] 0) (𝓝 (1 + V)) := by
    have h : Continuous fun ε : ℝ => (1 - ε) * (1 + V) := by fun_prop
    simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
  exact key ε hε

/-- The rate at which the worst ratio approaches `M`: linear in the largest dividend. -/
theorem sharpConst_sub_le_worstRatio (hΔ : 0 < Δ) (hΔK : Δ < K) (hS : K < S) (hD : IsSchedule Δ D) :
    sharpConst K S Δ - (K - Δ) / (S - K) * ((⨆ l, D l) / K / (1 - Δ / K)) ≤
      worstRatio.{u} K S Δ D := by
  have hK : 0 < K := hΔ.trans hΔK
  have hle : ∀ l, D l ≤ ⨆ l, D l := fun l => le_ciSup (Set.finite_range D).bddAbove l
  have hsup : 0 < ⨆ l, D l := (hD.2.1 ⟨0, hD.1⟩).trans_le (hle _)
  have h := le_worstRatio.{u} hΔK hS hD (V := sharpConst K S Δ - 1 -
    (K - Δ) / (S - K) * ((⨆ l, D l) / K / (1 - Δ / K))) fun s w hw => by
      have h1 := sInf_bracket_le_cost (strike_strictMono hD).monotone (strike_zero_pos hD hΔK) hw
        (slope_pos hΔK hS) (ratio_mem hΔ hΔK) (div_pos hsup hK)
        (by rw [strike_ratio hD hK]; linarith [div_pos hsup hK]) fun l => by
          have h2 := strike_succ_sub K D l
          rw [strike_last, ← add_div, div_le_div_iff_of_pos_right hK]
          linarith [hle l]
      have h3 : sharpConst K S Δ - 1 =
          sInf (bracket ((K - Δ) / (S - K)) (1 - Δ / K) '' Set.Ico 0 1) := add_sub_cancel_left _ _
      rwa [h3]
  linarith

end

/-- **Theorem 1(2).** If `S > K`, the American price is at most `M` times Black's approximation, for
every number of dividends, every schedule with total `Δ` and every market. Black's approximation is
positive in every such market, and `worstRatio` is the least upper bound of the ratios. -/
theorem american_le_sharpConst_mul_black.{u} (K S Δ : ℝ) (hΔ : 0 < Δ) (hΔK : Δ < K) (hS : K < S)
    (n : ℕ) (D : Fin n → ℝ) (hD : IsSchedule Δ D) :
    (∀ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (M : Market.{u} μ n (S - Δ)),
      0 < M.black (strike K D) ∧
      M.american (strike K D) ≤ sharpConst K S Δ * M.black (strike K D)) ∧
    IsLUB (ratioSet.{u} K S Δ D) (worstRatio.{u} K S Δ D) :=
  ⟨fun _ _ _ M => ⟨(sub_pos.2 hS).trans_le (sub_le_black M hD),
    american_le_sharpConst hΔ hΔK hS hD M⟩, isLUB_worstRatio hΔK hS hD⟩

/-- **Theorem 1(3).** If `S > K`, the worst ratio tends to `M` along every sequence of schedules
with total `Δ` whose largest dividend tends to `0`. The number of dividends may vary along the
sequence. Hence `M` is the supremum of the ratio over all numbers of dividends, all schedules with
total `Δ` and all markets. -/
theorem worstRatio_tendsto_sharpConst.{u} (K S Δ : ℝ) (hΔ : 0 < Δ) (hΔK : Δ < K) (hS : K < S) :
    (∀ (n : ℕ → ℕ) (D : (m : ℕ) → Fin (n m) → ℝ), (∀ m, IsSchedule Δ (D m)) →
      Tendsto (fun m => ⨆ l, D m l) atTop (𝓝 0) →
      Tendsto (fun m => worstRatio.{u} K S Δ (D m)) atTop (𝓝 (sharpConst K S Δ))) ∧
    IsLUB (allRatios.{u} K S Δ) (sharpConst K S Δ) := by
  have h1 : ∀ (n : ℕ → ℕ) (D : (m : ℕ) → Fin (n m) → ℝ), (∀ m, IsSchedule Δ (D m)) →
      Tendsto (fun m => ⨆ l, D m l) atTop (𝓝 0) →
      Tendsto (fun m => worstRatio.{u} K S Δ (D m)) atTop (𝓝 (sharpConst K S Δ)) := by
    intro n D hD hlim
    have h2 : Tendsto (fun m => sharpConst K S Δ -
        (K - Δ) / (S - K) * ((⨆ l, D m l) / K / (1 - Δ / K))) atTop (𝓝 (sharpConst K S Δ)) := by
      have := (((hlim.div_const K).div_const (1 - Δ / K)).const_mul ((K - Δ) / (S - K))).const_sub
        (sharpConst K S Δ)
      simpa using this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h2 tendsto_const_nhds
      (fun m => sharpConst_sub_le_worstRatio hΔ hΔK hS (hD m))
      fun m => worstRatio_le_sharpConst hΔ hΔK hS (hD m)
  refine ⟨h1, ?_, fun b hb => ?_⟩
  · rintro r ⟨n, D, hD, hr⟩
    exact ((isLUB_worstRatio.{u} hΔK hS hD).1 hr).trans (worstRatio_le_sharpConst hΔ hΔK hS hD)
  · have h2 := h1 (fun m => m + 1) (fun m _ => Δ / (m + 1)) (fun m => isSchedule_const hΔ m) (by
      simp only [ciSup_const]
      exact tendsto_const_div_atTop_nhds_zero_nat Δ |>.comp (tendsto_add_atTop_nat 1) |>.congr
        fun m => by simp)
    refine le_of_tendsto h2 (Eventually.of_forall fun m => ?_)
    exact (isLUB_worstRatio.{u} hΔK hS (isSchedule_const hΔ m)).2 fun r hr =>
      hb ⟨m + 1, _, isSchedule_const hΔ m, hr⟩

/-- The hedge used for `λ > 1` in the proof of Theorem 1(4): at a service time `σ > p`, all
constraints that involve the first date are slack, so the first weight can be lowered. -/
theorem exists_cheaper_hedge {n : ℕ} {k : Fin (n + 2) → ℝ} (hk : StrictMono k) (hk0 : 0 < k 0)
    {σ : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) (hpσ : k 0 / k (Fin.last (n + 1)) < σ) :
    ∃ w, IsHedge k (1 - σ) w ∧ ∑ l, w l < ∑ l, quantileWeight k σ l := by
  have hm := hk.monotone
  have hK : 0 < k (Fin.last (n + 1)) := hk0.trans_le (hm (Fin.zero_le _))
  have hmem := normalized_mem hm hk0
  have hint := intervalIntegrable_quantile hm hk0 hσ
  have hH := isHedge_quantileWeight hm hk0 hσ
  have hsum := integral_le_sum_quantileWeight hm hk0 hσ
  set c : Fin (n + 2) → ℝ := fun i => k i / k (Fin.last (n + 1)) with hc
  have hcm : StrictMono c := fun a b hab => div_lt_div_of_pos_right (hk hab) hK
  have hT := waitQuantile_antitoneOn hσ
  have hc01 : c 0 < c 1 := hcm Fin.zero_lt_one
  -- the slack
  set g := (c 1 - c 0) * (waitQuantile σ (c 0) - waitQuantile σ (c 1)) -
    ∫ m in (c 0)..(c 1), (waitQuantile σ (c 0) - waitQuantile σ m) with hg
  have hdrop : ∀ x ∈ Set.Ioo (c 0) (min (c 1) σ), waitQuantile σ (c 1) < waitQuantile σ x := by
    intro x hx
    have hx0 : 0 < x := (hmem 0).1.trans hx.1
    have hx1 : x < c 1 := hx.2.trans_le (min_le_left _ _)
    have hxσ : x < σ := hx.2.trans_le (min_le_right _ _)
    refine lt_of_le_of_ne (hT ⟨hx0, (hxσ.trans hσ.2).le⟩ (hmem 1) hx1.le) fun heq => ?_
    rcases lt_or_ge (c 1) σ with h | h
    · have h1 := waitTail_waitQuantile hσ (hmem 1).1 h
      rw [heq, waitTail_waitQuantile hσ hx0 hxσ] at h1
      exact hx1.ne h1
    · rw [waitQuantile_eq_zero hσ h] at heq
      exact (waitQuantile_pos hσ hx0 hxσ).ne heq
  have hg0 : 0 < g := by
    have hmin : c 0 < min (c 1) σ := lt_min hc01 hpσ
    have e : g = ∫ m in (c 0)..(c 1), (waitQuantile σ m - waitQuantile σ (c 1)) := by
      rw [hg, intervalIntegral.integral_sub intervalIntegrable_const (hint 0 1),
        intervalIntegral.integral_sub (hint 0 1) intervalIntegrable_const]
      simp only [intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hsub : IntervalIntegrable (fun m => waitQuantile σ m - waitQuantile σ (c 1)) volume
        (c 0) (c 1) := (hint 0 1).sub intervalIntegrable_const
    have hmem2 : min (c 1) σ ∈ Set.uIcc (c 0) (c 1) := by
      rw [Set.uIcc_of_le hc01.le]
      exact ⟨hmin.le, min_le_left _ _⟩
    have hsub1 := hsub.mono_set (Set.uIcc_subset_uIcc_left hmem2)
    have hsub2 := hsub.mono_set (Set.uIcc_subset_uIcc_right hmem2)
    rw [e, ← intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2]
    refine add_pos_of_pos_of_nonneg (intervalIntegral.intervalIntegral_pos_of_pos_on hsub1
      (fun x hx => sub_pos.2 (hdrop x hx)) hmin)
      (intervalIntegral.integral_nonneg (min_le_left _ _) fun x hx => sub_nonneg.2 ?_)
    exact hT ⟨(hmem 0).1.trans (hmin.trans_le hx.1), hx.2.trans (hmem 1).2⟩ (hmem 1) hx.2
  have hw0 : 0 < quantileWeight k σ 0 := by
    obtain ⟨x, hx⟩ := exists_between (lt_min hc01 hpσ)
    have h1 := hdrop x hx
    have h2 := hT (hmem 0) ⟨(hmem 0).1.trans hx.1, ((hx.2.trans_le (min_le_right _ _)).trans hσ.2).le⟩
      hx.1.le
    exact sub_pos.2 (h1.trans_le h2)
  set ε := min g (quantileWeight k σ 0) with hε
  have hε0 : 0 < ε := lt_min hg0 hw0
  refine ⟨fun l => quantileWeight k σ l - if l = 0 then ε else 0, ⟨hH.s_nonneg, fun l => ?_,
    fun i j hij => ?_⟩, ?_⟩
  · split_ifs with h
    · rw [h]
      exact sub_nonneg.2 (min_le_right _ _)
    · rw [sub_zero]
      exact hH.w_nonneg l
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · -- the constraints with slack
      have h1j : (1 : Fin (n + 2)) ≤ j := Fin.one_le_of_ne_zero hij.ne'
      have h1 := (hsum 1 j h1j).1
      have h2 := area_ge hσ (hmem 0).1 (hcm.monotone hij.le) (hmem j).2
      have h3 := intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_const (c := waitQuantile σ (c 0))).sub (hint 0 1))
        ((intervalIntegrable_const (c := waitQuantile σ (c 0))).sub (hint 1 j))
      have h4 : ∫ m in (c 1)..(c j), (waitQuantile σ (c 0) - waitQuantile σ m) =
          (c j - c 1) * (waitQuantile σ (c 0) - waitQuantile σ (c 1)) +
            ∫ m in (c 1)..(c j), (waitQuantile σ (c 1) - waitQuantile σ m) := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const (hint 1 j),
          intervalIntegral.integral_sub intervalIntegrable_const (hint 1 j)]
        simp only [intervalIntegral.integral_const, smul_eq_mul]
        ring
      have hset : (Finset.univ.filter fun l : Fin (n + 1) => 0 ≤ l.castSucc ∧ l.castSucc < j) =
          insert 0 (Finset.univ.filter fun l : Fin (n + 1) => 1 ≤ l.castSucc ∧ l.castSucc < j) := by
        ext l
        rcases Fin.eq_zero_or_eq_succ l with rfl | ⟨l', rfl⟩
        · simp [hij]
        · have h5 : (1 : Fin (n + 2)) ≤ l'.succ.castSucc := Fin.one_le_of_ne_zero (by
            simp [Fin.ext_iff])
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.succ_ne_zero, false_or, Fin.zero_le, h5]
      have hnot : (0 : Fin (n + 1)) ∉
          Finset.univ.filter fun l : Fin (n + 1) => 1 ≤ l.castSucc ∧ l.castSucc < j := by
        simp
      have hrest : ∑ l : Fin (n + 1) with 1 ≤ l.castSucc ∧ l.castSucc < j,
          (k j - k l.castSucc) * (quantileWeight k σ l - if l = 0 then ε else 0) =
          k (Fin.last (n + 1)) * ∑ l : Fin (n + 1) with 1 ≤ l.castSucc ∧ l.castSucc < j,
            (c j - c l.castSucc) * quantileWeight k σ l := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl => ?_
        have h5 : l ≠ 0 := fun h => hnot (h ▸ hl)
        have h6 : ∀ a, k (Fin.last (n + 1)) * c a = k a := fun a => mul_div_cancel₀ _ hK.ne'
        rw [ite_eq_right h5, sub_zero, ← h6 j, ← h6 l.castSucc]
        ring
      rw [hset, Finset.sum_insert hnot, hrest, ite_eq_left rfl, Fin.castSucc_zero]
      have h6 : ∀ a, k (Fin.last (n + 1)) * c a = k a := fun a => mul_div_cancel₀ _ hK.ne'
      rw [← h6 j, ← h6 0]
      have hq0 : quantileWeight k σ 0 = waitQuantile σ (c 0) - waitQuantile σ (c 1) := rfl
      have h7 : (c j - c 0) * ε ≤ g := by
        have h8 : c j - c 0 ≤ 1 := by linarith [(hmem j).2, (hmem 0).1]
        have h9 : (c j - c 0) * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right h8 hε0.le
        linarith [min_le_left g (quantileWeight k σ 0)]
      have h8 : c j - c 0 ≤ (1 - σ) * c j + ((c j - c 0) * (quantileWeight k σ 0 - ε) +
          ∑ l : Fin (n + 1) with 1 ≤ l.castSucc ∧ l.castSucc < j,
            (c j - c l.castSucc) * quantileWeight k σ l) := by
        rw [hq0]
        linarith
      have h9 := mul_le_mul_of_nonneg_left h8 hK.le
      linarith
    · refine (hH.cover _ _ hij).trans (le_of_eq ?_)
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      have h5 : l ≠ 0 := by
        rintro rfl
        exact absurd (Finset.mem_filter.1 hl).2.1 (not_le.2 (Fin.succ_pos i'))
      rw [ite_eq_right h5, sub_zero]
  · rw [Finset.sum_sub_distrib]
    simp [hε0]

/-- **Theorem 1(4).** Let `S > K`. If `λ ≤ 1`, the worst ratio of every schedule with total `Δ` is
`M = 1 + λ`. If `λ > 1`, the worst ratio of every schedule with total `Δ` is strictly below `M`. -/
theorem worstRatio_dichotomy.{u} (K S Δ : ℝ) (hΔ : 0 < Δ) (hΔK : Δ < K) (hS : K < S) :
    (lam K S Δ ≤ 1 → sharpConst K S Δ = 1 + lam K S Δ ∧
      ∀ (n : ℕ) (D : Fin n → ℝ), IsSchedule Δ D →
        worstRatio.{u} K S Δ D = sharpConst K S Δ) ∧
    (1 < lam K S Δ → ∀ (n : ℕ) (D : Fin n → ℝ), IsSchedule Δ D →
      worstRatio.{u} K S Δ D < sharpConst K S Δ) := by
  have hK : 0 < K := hΔ.trans hΔK
  have ha := slope_pos hΔK hS
  have hp := ratio_mem hΔ hΔK
  have hlam := lam_eq (Δ := Δ) hK.ne' hS
  refine ⟨fun hl => ?_, fun hl n D hD => ?_⟩
  · have hM := sharpConst_eq_one_add_lam hΔ hΔK hS hl
    refine ⟨hM, fun n D hD => le_antisymm (worstRatio_le_sharpConst hΔ hΔK hS hD) ?_⟩
    rw [hM]
    refine le_worstRatio hΔK hS hD fun s w hw => ?_
    have h1 : lam K S Δ = (K - Δ) / (S - K) * (Δ / K) := by
      rw [hlam]
      ring
    have h2 : Δ ≤ s * K + Δ * ∑ l, w l := by
      have h3 := hw.cover 0 (Fin.last n) (Fin.lt_def.2 hD.1)
      rw [strike_last, strike_zero hD] at h3
      have h4 : ∑ l : Fin n with 0 ≤ l.castSucc ∧ l.castSucc < Fin.last n,
          (K - strike K D l.castSucc) * w l ≤ Δ * ∑ l, w l := by
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_right ?_ (hw.w_nonneg l)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun l _ _ => mul_nonneg hΔ.le (hw.w_nonneg l))
        have := (strike_strictMono (K := K) hD).monotone (Fin.zero_le l.castSucc)
        rw [strike_zero hD] at this
        linarith
      linarith
    have hW : 0 ≤ ∑ l, w l := Finset.sum_nonneg fun l _ => hw.w_nonneg l
    have hs := hw.s_nonneg
    rw [h1] at hl ⊢
    set a := (K - Δ) / (S - K) with hadef
    have h5 : Δ / K * K = Δ := div_mul_cancel₀ _ hK.ne'
    have h6 : 0 < Δ / K := div_pos hΔ hK
    -- in units of the last strike
    have h7 : Δ / K ≤ s + Δ / K * ∑ l, w l := by
      have h8 : K * (Δ / K) ≤ K * (s + Δ / K * ∑ l, w l) := by
        have : K * (s + Δ / K * ∑ l, w l) = s * K + Δ / K * K * ∑ l, w l := by ring
        rw [this, h5, mul_comm, h5]
        exact h2
      exact le_of_mul_le_mul_left h8 hK
    rcases le_or_gt (Δ / K) s with h8 | h8
    · have := mul_le_mul_of_nonneg_left h8 ha.le
      linarith
    · have h9 : (1 - a * (Δ / K)) * (Δ / K - s) ≥ 0 :=
        mul_nonneg (by linarith) (by linarith)
      have h10 : Δ / K * (a * (Δ / K)) ≤ Δ / K * (a * s + ∑ l, w l) := by
        nlinarith
      exact le_of_mul_le_mul_left h10 h6
  · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos hD.1).symm⟩
    obtain ⟨σ, hσ, hmin⟩ := (sharpConst_isLeast K S Δ hΔ hΔK hS).1
    have hmin' : bracket ((K - Δ) / (S - K)) (1 - Δ / K) σ = sharpConst K S Δ - 1 := hmin
    have hpσ : 1 - Δ / K < σ := by
      by_contra hcon
      rw [hlam] at hl
      obtain ⟨σ', hσ', h1⟩ := exists_bracket_lt hp hl
      have h2 := sharpConst_le (K := K) (S := S) (Δ := Δ) hΔK hS hσ'
      have h3 : sharpBracket K S Δ σ' = bracket ((K - Δ) / (S - K)) (1 - Δ / K) σ' := rfl
      rw [bracket, waitQuantile_eq_zero hσ (not_lt.1 hcon), add_zero] at hmin'
      have h4 := mul_le_mul_of_nonneg_left
        (show 1 - (1 - Δ / K) ≤ 1 - σ by linarith [not_lt.1 hcon]) ha.le
      linarith
    obtain ⟨w, hw, hlt⟩ := exists_cheaper_hedge (strike_strictMono (K := K) hD)
      (strike_zero_pos hD hΔK) hσ (by rw [strike_ratio hD hK]; exact hpσ)
    rw [sum_quantileWeight (strike_strictMono hD).monotone (strike_zero_pos hD hΔK) hσ,
      strike_ratio hD hK] at hlt
    have h1 := worstRatio_le_of_hedge.{u} hΔK hS hD hw (by linarith [hσ.1])
    rw [bracket] at hmin'
    linarith

end AmericanCallSharpCeilingBlackQuotes
