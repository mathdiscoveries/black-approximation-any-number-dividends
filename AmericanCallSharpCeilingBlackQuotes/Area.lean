/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallSharpCeilingBlackQuotes.Renewal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The area identity and the least solution

For `T_σ = q_σ` and `0 ≤ σ < 1` this file proves `∫_κ^κ' (T_σ(κ) - T_σ(m)) dm ≥ σ κ' - κ` for
`0 < κ ≤ κ' ≤ 1` (Lemma 2 of the written proof), with equality at a point `κ' = h(κ) > κ` if
`κ < σ`. It also proves for `p > 0` that on `[p, 1]` the function `T_σ` lies below every nonnegative
nonincreasing `Q` that satisfies this inequality for all `κ < κ'` in `[p, 1]` (Lemma 3). The
area is written as `∫_0^t (κ' - y(v))^+ dv` with `t = T_σ(κ)`, by exchanging two integrals.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace AmericanCallSharpCeilingBlackQuotes

/-- `y` and `T_σ` are inverse to each other in the sense of a quantile. -/
theorem waitQuantile_le_iff {σ x t : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) (hx : x ∈ Set.Ioc (0 : ℝ) 1)
    (ht : 0 ≤ t) : waitQuantile σ x ≤ t ↔ waitTail σ t ≤ x :=
  ⟨fun h => (waitTail_antitone hσ h).trans (waitQuantile_isLeast σ x hσ hx).1.2,
    fun h => (waitQuantile_isLeast σ x hσ hx).2 ⟨ht, h⟩⟩

theorem waitQuantile_antitoneOn {σ : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) :
    AntitoneOn (waitQuantile σ) (Set.Ioc 0 1) := fun x hx _ hy hxy =>
  (waitQuantile_le_iff hσ hy (waitQuantile_nonneg σ x)).2
    ((waitQuantile_isLeast σ x hσ hx).1.2.trans hxy)

/-- The tail takes the value `x` at its quantile, by continuity. -/
theorem waitTail_waitQuantile {σ x : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) (hx0 : 0 < x) (hx : x < σ) :
    waitTail σ (waitQuantile σ x) = x := by
  have hx1 : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨hx0, (hx.trans hσ.2).le⟩
  have hpos := waitQuantile_pos hσ hx0 hx
  refine le_antisymm (waitQuantile_isLeast σ x hσ hx1).1.2 ?_
  have hc : Tendsto (waitTail σ) (𝓝[<] waitQuantile σ x) (𝓝 (waitTail σ (waitQuantile σ x))) :=
    ((waitTail_continuousOn hσ).continuousAt (Ici_mem_nhds hpos)).tendsto.mono_left
      nhdsWithin_le_nhds
  refine ge_of_tendsto hc ?_
  filter_upwards [Ioo_mem_nhdsLT hpos] with t ht
  by_contra h
  exact absurd ((waitQuantile_le_iff hσ hx1 ht.1.le).2 (not_le.1 h).le) (not_le.2 ht.2)

/-- The area under the graph of the quantile, computed along the other axis. This is the step
"the area is" in both cases of the proof of Lemma 2. -/
theorem area_eq {σ κ κ' : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) (hκ : 0 < κ) (hκκ : κ ≤ κ')
    (hκ' : κ' ≤ 1) :
    ∫ m in κ..κ', (waitQuantile σ κ - waitQuantile σ m) =
      ∫ v in (0 : ℝ)..(waitQuantile σ κ), max (κ' - waitTail σ v) 0 := by
  set t := waitQuantile σ κ with ht
  have ht0 : 0 ≤ t := waitQuantile_nonneg σ κ
  have hκ1 : κ ∈ Set.Ioc (0 : ℝ) 1 := ⟨hκ, hκκ.trans hκ'⟩
  have hS : MeasurableSet {z : ℝ × ℝ | waitTail σ z.2 ≤ z.1} :=
    measurableSet_le ((waitTail_antitone hσ).measurable.comp measurable_snd) measurable_fst
  let f : ℝ → ℝ → ℝ := fun m v => {z : ℝ × ℝ | waitTail σ z.2 ≤ z.1}.indicator (fun _ => 1) (m, v)
  have : IsFiniteMeasure (volume.restrict (Set.uIoc κ κ')) := by
    rw [Set.uIoc_of_le hκκ]
    infer_instance
  have : IsFiniteMeasure (volume.restrict (Set.uIoc 0 t)) := by
    rw [Set.uIoc_of_le ht0]
    infer_instance
  have hf : Integrable (Function.uncurry f)
      ((volume.restrict (Set.uIoc κ κ')).prod (volume.restrict (Set.uIoc 0 t))) := by
    have h0 : Function.uncurry f = {z : ℝ × ℝ | waitTail σ z.2 ≤ z.1}.indicator fun _ => (1 : ℝ) := rfl
    rw [h0]
    exact (integrable_const 1).indicator hS
  rw [Measure.prod_restrict] at hf
  have hswap := intervalIntegral_intervalIntegral_swap hf
  have hl : ∀ m ∈ Set.uIcc κ κ', ∫ v in (0 : ℝ)..t, f m v = t - waitQuantile σ m := by
    intro m hm
    rw [Set.uIcc_of_le hκκ] at hm
    have hm1 : m ∈ Set.Ioc (0 : ℝ) 1 := ⟨hκ.trans_le hm.1, hm.2.trans hκ'⟩
    have hq0 := waitQuantile_nonneg σ m
    have hqt : waitQuantile σ m ≤ t := waitQuantile_antitoneOn hσ hκ1 hm1 hm.1
    have : ∀ v ∈ Set.Ioc 0 t, f m v = (Set.Ici (waitQuantile σ m)).indicator (fun _ => (1 : ℝ)) v := by
      intro v hv
      by_cases h : waitQuantile σ m ≤ v
      · rw [Set.indicator_of_mem (by exact h)]
        exact Set.indicator_of_mem
          (show (m, v) ∈ {z : ℝ × ℝ | waitTail σ z.2 ≤ z.1} from
            (waitQuantile_le_iff hσ hm1 hv.1.le).1 h) _
      · rw [Set.indicator_of_notMem (by exact h)]
        exact Set.indicator_of_notMem
          (show (m, v) ∉ {z : ℝ × ℝ | waitTail σ z.2 ≤ z.1} from fun h' =>
            h ((waitQuantile_le_iff hσ hm1 hv.1.le).2 h')) _
    rw [intervalIntegral.integral_of_le ht0, setIntegral_congr_fun measurableSet_Ioc this,
      integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
    simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ]
    have h3 : volume.real (Set.Ici (waitQuantile σ m) ∩ Set.Ioc 0 t) =
        volume.real (Set.Icc (waitQuantile σ m) t) := by
      refine measureReal_congr ?_
      have : (Set.Ici (waitQuantile σ m) ∩ Set.Ioc 0 t) = Set.Icc (waitQuantile σ m) t \ {0} := by
        ext v
        simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_sdiff, Set.mem_Icc,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨⟨h1, h3⟩, h2.ne'⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          exact ⟨h1, lt_of_le_of_ne (hq0.trans h1) (Ne.symm h3), h2⟩
      rw [this]
      exact sdiff_null_ae_eq_self (measure_singleton 0)
    rw [h3, Real.volume_real_Icc_of_le hqt]
  have hr : ∀ v ∈ Set.Ioo 0 t, ∫ m in κ..κ', f m v = max (κ' - waitTail σ v) 0 := by
    intro v hv
    have hyv : κ < waitTail σ v := by
      by_contra h
      exact absurd ((waitQuantile_le_iff hσ hκ1 hv.1.le).2 (not_lt.1 h)) (not_le.2 hv.2)
    have : ∀ m ∈ Set.Ioc κ κ', f m v = (Set.Ici (waitTail σ v)).indicator (fun _ => (1 : ℝ)) m := by
      intro m _
      rfl
    rw [intervalIntegral.integral_of_le hκκ, setIntegral_congr_fun measurableSet_Ioc this,
      integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
    simp only [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ]
    have h3 : Set.Ici (waitTail σ v) ∩ Set.Ioc κ κ' = Set.Icc (waitTail σ v) κ' := by
      ext m
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hyv.trans_le h.1, h.2⟩⟩
    rw [h3, Real.volume_real_Icc]
  rw [← intervalIntegral.integral_congr hl, hswap]
  rw [intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le ht0,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo hr

theorem intervalIntegrable_posPart {σ : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) (c a b : ℝ) :
    IntervalIntegrable (fun v => max (c - waitTail σ v) 0) volume a b := by
  have h : Monotone fun v => max (c - waitTail σ v) 0 := fun u v huv =>
    max_le_max (by linarith [waitTail_antitone hσ huv]) le_rfl
  exact h.intervalIntegrable

/-- The renewal equation as a statement on the area over the last interval of length `σ`. -/
theorem integral_sub_waitTail {σ : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) (c : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∫ v in (t - σ)..t, (c - waitTail σ v) = σ * c - waitTail σ t := by
  rw [intervalIntegral.integral_sub intervalIntegrable_const (waitTail_intervalIntegrable hσ _ _),
    ← waitTail_renewal hσ ht]
  simp

/-- The inequality (1.1) of Lemma 2. -/
theorem area_ge {σ κ κ' : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) (hκ : 0 < κ) (hκκ : κ ≤ κ')
    (hκ' : κ' ≤ 1) :
    σ * κ' - κ ≤ ∫ m in κ..κ', (waitQuantile σ κ - waitQuantile σ m) := by
  rw [area_eq hσ hκ hκκ hκ']
  set t := waitQuantile σ κ with ht
  have ht0 : 0 ≤ t := waitQuantile_nonneg σ κ
  have h1 := (waitQuantile_isLeast σ κ hσ ⟨hκ, hκκ.trans hκ'⟩).1.2
  have h2 := integral_sub_waitTail hσ κ' ht0
  have hP := intervalIntegrable_posPart hσ κ'
  have h3 : ∫ v in (t - σ)..t, (κ' - waitTail σ v) ≤ ∫ v in (t - σ)..t, max (κ' - waitTail σ v) 0 :=
    intervalIntegral.integral_mono_on (by linarith [hσ.1])
      (intervalIntegrable_const.sub (waitTail_intervalIntegrable hσ _ _)) (hP _ _)
      fun v _ => le_max_left _ _
  have h4 : ∫ v in (t - σ)..t, max (κ' - waitTail σ v) 0 ≤
      ∫ v in (0 : ℝ)..t, max (κ' - waitTail σ v) 0 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hP (t - σ) 0) (hP 0 t)]
    have : ∫ v in (t - σ)..0, max (κ' - waitTail σ v) 0 ≤ 0 := by
      rcases le_total (t - σ) 0 with h | h
      · refine le_of_eq ?_
        rw [intervalIntegral.integral_of_le h, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_eq_zero_of_forall_eq_zero fun v hv => ?_
        rw [waitTail_of_neg hσ hv.2]
        exact max_eq_right (by linarith)
      · rw [intervalIntegral.integral_symm]
        exact neg_nonpos.2 (intervalIntegral.integral_nonneg h fun v _ => le_max_right _ _)
    linarith
  linarith

/-- The point `h(κ)` of Lemma 2, where equality holds, with a lower bound on its distance from `κ`.
The bound `(1 - σ) κ` replaces the compactness argument for `δ` in the proof of Lemma 3. -/
theorem exists_area_eq {σ κ : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) (hκ : 0 < κ) (hκσ : κ < σ) :
    ∃ h, κ + (1 - σ) * κ ≤ h ∧ h ≤ 1 ∧
      ∫ m in κ..h, (waitQuantile σ κ - waitQuantile σ m) = σ * h - κ := by
  set t := waitQuantile σ κ with ht
  have ht0 : 0 ≤ t := waitQuantile_nonneg σ κ
  have hy : waitTail σ t = κ := waitTail_waitQuantile hσ hκ hκσ
  have hσ0 : 0 < σ := hκ.trans hκσ
  have hmono := waitTail_antitone hσ
  -- in both cases `h = y(t - σ)`, since `y = 1` on the negative numbers
  have hgap : waitTail σ t ≤ σ * waitTail σ (t - σ) := by
    rw [waitTail_renewal hσ ht0]
    refine (intervalIntegral.integral_mono_on (by linarith) (waitTail_intervalIntegrable hσ _ _)
      intervalIntegrable_const fun v hv => hmono hv.1).trans_eq ?_
    simp
  have hle1 := waitTail_le_one hσ (t - σ)
  have hge : κ ≤ waitTail σ (t - σ) := hy ▸ hmono (by linarith)
  have hlow : κ + (1 - σ) * κ ≤ waitTail σ (t - σ) := by
    have h1 : (1 - σ) * κ ≤ (1 - σ) * waitTail σ (t - σ) :=
      mul_le_mul_of_nonneg_left hge (by linarith [hσ.2])
    linarith
  refine ⟨waitTail σ (t - σ), hlow, hle1, ?_⟩
  rw [area_eq hσ hκ hge hle1, ← ht]
  set c := waitTail σ (t - σ) with hc
  have hP := intervalIntegrable_posPart hσ c
  have h2 := integral_sub_waitTail hσ c ht0
  have h3 : ∫ v in (t - σ)..t, max (c - waitTail σ v) 0 = ∫ v in (t - σ)..t, (c - waitTail σ v) := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le (by linarith)] at hv
    exact max_eq_left (by linarith [hmono hv.1])
  have h4 : ∫ v in (0 : ℝ)..(t - σ), max (c - waitTail σ v) 0 = 0 := by
    rcases le_total 0 (t - σ) with h | h
    · rw [intervalIntegral.integral_of_le h]
      refine setIntegral_eq_zero_of_forall_eq_zero fun v hv => ?_
      exact max_eq_right (by linarith [hmono hv.2])
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le h,
        integral_Ioc_eq_integral_Ioo, setIntegral_eq_zero_of_forall_eq_zero, neg_zero]
      intro v hv
      rcases h.eq_or_lt with h' | h'
      · exact absurd hv.1 (by linarith [hv.2])
      · rw [waitTail_of_neg hσ hv.2, hc, waitTail_of_neg hσ h', sub_self, max_self]
  have h5 := intervalIntegral.integral_add_adjacent_intervals (hP 0 (t - σ)) (hP (t - σ) t)
  rw [← h5, h4, h3, h2, hy]
  ring

/-- Lemma 3, the least solution. The strictly decreasing function `2 - κ` replaces the choice of a
rightmost point in the written proof. -/
theorem waitQuantile_le_of_area {σ p : ℝ} (hσ : σ ∈ Set.Ico (0 : ℝ) 1) (hp : 0 < p) {Q : ℝ → ℝ}
    (hQ : AntitoneOn Q (Set.Icc p 1)) (hQ0 : ∀ κ ∈ Set.Icc p 1, 0 ≤ Q κ)
    (harea : ∀ κ ∈ Set.Icc p 1, ∀ κ' ∈ Set.Icc p 1, κ < κ' →
      σ * κ' - κ ≤ ∫ m in κ..κ', (Q κ - Q m)) :
    ∀ κ ∈ Set.Icc p 1, waitQuantile σ κ ≤ Q κ := by
  have hT : AntitoneOn (waitQuantile σ) (Set.Icc p 1) :=
    (waitQuantile_antitoneOn hσ).mono fun x hx => ⟨hp.trans_le hx.1, hx.2⟩
  have hint : ∀ a ∈ Set.Icc p 1, ∀ b ∈ Set.Icc p 1, ∀ f : ℝ → ℝ, AntitoneOn f (Set.Icc p 1) →
      IntervalIntegrable f volume a b := fun a ha b hb f hf =>
    (hf.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  -- it is enough to bound `d = T - Q` by `ε (2 - κ)` for every `ε > 0`
  suffices H : ∀ ε > 0, ∀ κ ∈ Set.Icc p 1, waitQuantile σ κ - Q κ ≤ ε * (2 - κ) by
    intro κ hκ
    have h2 : 0 < 2 - κ := by linarith [hκ.2]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := H (ε / (2 - κ)) (div_pos hε h2) κ hκ
    rw [div_mul_cancel₀ _ h2.ne'] at this
    linarith
  intro ε hε
  by_contra hcon
  push Not at hcon
  obtain ⟨κ₀, hκ₀, hd₀⟩ := hcon
  set e : ℝ → ℝ := fun κ => waitQuantile σ κ - Q κ - ε * (2 - κ) with he
  have hne : (e '' Set.Icc p 1).Nonempty := ⟨_, κ₀, hκ₀, rfl⟩
  have hp1 : p ∈ Set.Icc p 1 := ⟨le_rfl, hκ₀.1.trans hκ₀.2⟩
  have hbdd : BddAbove (e '' Set.Icc p 1) := by
    refine ⟨waitQuantile σ p, ?_⟩
    rintro _ ⟨κ, hκ, rfl⟩
    have h1 := hT hp1 hκ hκ.1
    have h2 := hQ0 κ hκ
    have h3 : 0 ≤ ε * (2 - κ) := mul_nonneg hε.le (by linarith [hκ.2])
    simp only [he]
    linarith
  set m := sSup (e '' Set.Icc p 1) with hm
  have hm0 : 0 < m := lt_of_lt_of_le (by simp only [he]; linarith) (le_csSup hbdd ⟨κ₀, hκ₀, rfl⟩)
  set δ := (1 - σ) * p with hδ
  have hδ0 : 0 < δ := mul_pos (by linarith [hσ.2]) hp
  have hstep : ∀ κ ∈ Set.Icc p 1, e κ ≤ max 0 (m - ε * δ / 2) := by
    intro κ hκ
    have hκ0 : 0 < κ := hp.trans_le hκ.1
    rcases lt_or_ge κ σ with hκσ | hκσ
    · refine le_max_of_le_right ?_
      obtain ⟨h, hh1, hh2, hh3⟩ := exists_area_eq hσ hκ0 hκσ
      have hδh : δ ≤ h - κ := by
        have : (1 - σ) * p ≤ (1 - σ) * κ := mul_le_mul_of_nonneg_left hκ.1 (by linarith [hσ.2])
        linarith
      have hκh : κ < h := by linarith
      have hhI : h ∈ Set.Icc p 1 := ⟨hκ.1.trans hκh.le, hh2⟩
      have h4 := harea κ hκ h hhI hκh
      have iT := hint κ hκ h hhI _ hT
      have iQ := hint κ hκ h hhI _ hQ
      have iL : IntervalIntegrable (fun x : ℝ => ε * (2 - x)) volume κ h :=
        (by fun_prop : Continuous fun x : ℝ => ε * (2 - x)).intervalIntegrable _ _
      have h5 : ∫ x in κ..h, e x ≤ ∫ _ in κ..h, m := by
        refine intervalIntegral.integral_mono_on hκh.le ((iT.sub iQ).sub iL)
          intervalIntegrable_const fun x hx => ?_
        exact le_csSup hbdd ⟨x, ⟨hκ.1.trans hx.1, hx.2.trans hh2⟩, rfl⟩
      have h6 : ∫ x in κ..h, e x = (∫ x in κ..h, waitQuantile σ x) - (∫ x in κ..h, Q x) -
          ∫ x in κ..h, ε * (2 - x) := by
        simp only [he]
        rw [intervalIntegral.integral_sub (iT.sub iQ) iL, intervalIntegral.integral_sub iT iQ]
      have h7 : ∫ x in κ..h, ε * (2 - x) = ε * (2 * (h - κ) - (h ^ 2 - κ ^ 2) / 2) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
          integral_id]
        simp only [intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [intervalIntegral.integral_sub intervalIntegrable_const iT] at hh3
      rw [intervalIntegral.integral_sub intervalIntegrable_const iQ] at h4
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hh3 h4 h5
      have h8 : (h - κ) * e κ ≤ (h - κ) * (m - ε * δ / 2) := by
        have h9 : ε * (h - κ) * δ ≤ ε * (h - κ) * (h - κ) :=
          mul_le_mul_of_nonneg_left hδh (mul_nonneg hε.le (by linarith))
        simp only [he]
        nlinarith [h6, h7, h5, hh3, h4, h9]
      exact le_of_mul_le_mul_left h8 (by linarith)
    · refine le_max_of_le_left ?_
      have h1 := waitQuantile_eq_zero hσ hκσ
      have h2 := hQ0 κ hκ
      have h3 : 0 ≤ ε * (2 - κ) := mul_nonneg hε.le (by linarith [hκ.2])
      simp only [he]
      linarith
  have h1 : m ≤ max 0 (m - ε * δ / 2) := csSup_le hne (by
    rintro _ ⟨κ, hκ, rfl⟩
    exact hstep κ hκ)
  have h2 : 0 < ε * δ / 2 := by positivity
  rcases le_max_iff.1 h1 with h | h <;> linarith

end AmericanCallSharpCeilingBlackQuotes
