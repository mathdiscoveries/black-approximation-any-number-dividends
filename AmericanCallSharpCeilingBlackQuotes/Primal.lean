/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AmericanCallSharpCeilingBlackQuotes.Duality
public import AmericanCallSharpCeilingBlackQuotes.Hedge
public import AmericanCallSharpCeilingBlackQuotes.Ladder

/-!
# Markets from a dual solution

If every hedge costs at least `V`, there are ladder markets in which every European price is at most
`B = S - K` and the American price is almost `(1 + V) B`. This is the direction "≥" of Proposition 7
in the written proof.
-/

@[expose] public section

open MeasureTheory

namespace AmericanCallSharpCeilingBlackQuotes

universe u

/-- The dual solution (3.2), for any common lower bound `V` of the hedge costs. Its value is at least
`B V`, where the written proof has equality with `B` times the minimal cost. The variable `x` is
indexed by all pairs of dates and vanishes unless the first is earlier. -/
theorem exists_dual_weights {n : ℕ} {k : Fin (n + 1) → ℝ} (hk0 : 0 < k 0) {B V : ℝ} (hB : 0 < B)
    (hV : ∀ (s : ℝ) (w : Fin n → ℝ), IsHedge k s w → V ≤ k 0 / B * s + ∑ l, w l) :
    ∃ x : Fin (n + 1) × Fin (n + 1) → ℝ, (∀ r, 0 ≤ x r) ∧ (∀ r, ¬ r.1 < r.2 → x r = 0) ∧
      ∑ r, k r.2 * x r ≤ k 0 ∧
      (∀ l : Fin n, ∑ r, (if r.1 ≤ l.castSucc ∧ l.castSucc < r.2 then (k r.2 - k l.castSucc) * x r
        else 0) ≤ B) ∧
      B * V ≤ ∑ r, (k r.2 - k r.1) * x r := by
  let A : Fin (n + 1) × Fin (n + 1) → Option (Fin n) → ℝ := fun r j => if r.1 < r.2 then
    -(j.elim (k r.2) fun l => if r.1 ≤ l.castSucc ∧ l.castSucc < r.2 then k r.2 - k l.castSucc else 0)
    else 0
  let b : Fin (n + 1) × Fin (n + 1) → ℝ := fun r => if r.1 < r.2 then -(k r.2 - k r.1) else 0
  let c : Option (Fin n) → ℝ := fun j => -(j.elim (k 0 / B) fun _ => 1)
  have hcost : ∀ x : Option (Fin n) → ℝ, ∑ j, c j * x j = -(k 0 / B * x none + ∑ l, x (some l)) := by
    intro x
    rw [Fintype.sum_option]
    simp only [c, Option.elim, neg_mul, one_mul, Finset.sum_neg_distrib]
    ring
  have hrow : ∀ (x : Option (Fin n) → ℝ) (r : Fin (n + 1) × Fin (n + 1)), r.1 < r.2 →
      ∑ j, A r j * x j = -(x none * k r.2 + ∑ l : Fin n with r.1 ≤ l.castSucc ∧ l.castSucc < r.2,
        (k r.2 - k l.castSucc) * x (some l)) := by
    intro x r hr
    rw [Fintype.sum_option, Finset.sum_filter]
    simp only [A, ite_eq_left hr, Option.elim]
    rw [neg_add, ← Finset.sum_neg_distrib]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> ring
  obtain ⟨y, hy, hyc, hyb⟩ := exists_dual A b c (-V)
    (by
      intro x hx hr
      rw [hcost]
      refine neg_le_neg (hV (x none) (fun l => x (some l)) ⟨hx _, fun l => hx _, fun i j hij => ?_⟩)
      have h := hr (i, j)
      rw [hrow x (i, j) hij] at h
      simp only [b, ite_eq_left hij] at h
      linarith)
    (by
      intro x hx _
      rw [hcost]
      have h1 := mul_nonneg (div_pos hk0 hB).le (hx none)
      have h2 : 0 ≤ ∑ l, x (some l) := Finset.sum_nonneg fun l _ => hx _
      linarith)
  refine ⟨fun r => if r.1 < r.2 then B * y r else 0, fun r => ?_, fun r hr => ite_eq_right hr,
    ?_, fun l => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact mul_nonneg hB.le (hy r)
    · exact le_rfl
  · have h := mul_le_mul_of_nonneg_left (hyc none) hB.le
    have e1 : B * c none = -k 0 := by
      simp only [c, Option.elim]
      field_simp
    have e2 : B * ∑ r, y r * A r none = -∑ r, k r.2 * (if r.1 < r.2 then B * y r else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [A, Option.elim]
      split_ifs <;> ring
    rw [e1, e2] at h
    linarith
  · have h := mul_le_mul_of_nonneg_left (hyc (some l)) hB.le
    have e1 : B * c (some l) = -B := by
      simp only [c, Option.elim]
      ring
    have e2 : B * ∑ r, y r * A r (some l) = -∑ r, (if r.1 ≤ l.castSucc ∧ l.castSucc < r.2 then
        (k r.2 - k l.castSucc) * (if r.1 < r.2 then B * y r else 0) else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [A, Option.elim]
      split_ifs <;> ring
    rw [e1, e2] at h
    linarith
  · have h := mul_le_mul_of_nonneg_left hyb hB.le
    have e2 : B * ∑ r, y r * b r = -∑ r, (k r.2 - k r.1) * (if r.1 < r.2 then B * y r else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [b]
      split_ifs <;> ring
    rw [e2] at h
    linarith

/-- The step "Absorbing slack". One truncation at the last date whose mean is too large replaces the
backward recursion of the written proof. -/
theorem exists_truncation {ι : Type*} [Fintype ι] {n : ℕ} {q : ι → ℝ} (hq : ∀ t, 0 ≤ q t)
    {z : ι → Fin (n + 1) → ℝ} (hz : ∀ t, Antitone (z t)) (h0 : ∀ t i, 0 ≤ z t i) {c : ℝ}
    (hc : ∑ t, q t * z t (Fin.last n) ≤ c) :
    ∃ z' : ι → Fin (n + 1) → ℝ, (∀ t, Antitone (z' t)) ∧ (∀ t i, 0 ≤ z' t i) ∧
      (∀ t i, z' t i ≤ z t i) ∧ ∀ i, ∑ t, q t * z' t i = min (∑ t, q t * z t i) c := by
  set m : Fin (n + 1) → ℝ := fun i => ∑ t, q t * z t i with hm
  have hmanti : Antitone m := fun i j hij => Finset.sum_le_sum fun t _ =>
    mul_le_mul_of_nonneg_left (hz t hij) (hq t)
  by_cases hex : ∃ i, c < m i
  · have hne : (Finset.univ.filter fun i => c < m i).Nonempty := by
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
    obtain ⟨i, hi, hmax⟩ : ∃ i, c < m i ∧ ∀ j, c < m j → j ≤ i :=
      ⟨_, (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2, fun j hj =>
        Finset.le_max' _ j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)⟩
    have hil : i ≠ Fin.last n := fun h => absurd hc (not_le.2 (h ▸ hi))
    obtain ⟨l, rfl⟩ : ∃ l : Fin n, i = l.castSucc := ⟨i.castPred hil, (Fin.castSucc_castPred i hil).symm⟩
    have hl : m l.succ ≤ c := by
      by_contra hcon
      exact absurd (hmax _ (not_le.1 hcon)) (not_le.2 Fin.castSucc_lt_succ)
    have hd : 0 < m l.castSucc - m l.succ := by linarith
    set ϑ := (c - m l.succ) / (m l.castSucc - m l.succ) with hϑ
    have hϑ0 : 0 ≤ ϑ := div_nonneg (by linarith) hd.le
    have hϑ1 : ϑ ≤ 1 := (div_le_one hd).2 (by linarith)
    let g : ι → ℝ := fun t => (1 - ϑ) * z t l.succ + ϑ * z t l.castSucc
    have hstep : ∀ t, z t l.succ ≤ z t l.castSucc := fun t =>
      hz t (Fin.castSucc_lt_succ (i := l)).le
    have hg1 : ∀ t, z t l.succ ≤ g t := fun t => by
      have := mul_le_mul_of_nonneg_left (hstep t) hϑ0
      simp only [g]
      linarith
    have hg2 : ∀ t, g t ≤ z t l.castSucc := fun t => by
      have := mul_le_mul_of_nonneg_left (hstep t) (sub_nonneg.2 hϑ1)
      simp only [g]
      linarith
    refine ⟨fun t i => if i ≤ l.castSucc then g t else z t i, fun t => ?_, fun t i => ?_,
      fun t i => ?_, fun i => ?_⟩
    · intro i j hij
      dsimp only
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (hij.trans h1) h2
      · exact (hz t (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 h1))).trans (hg1 t)
      · exact hz t hij
    · dsimp only
      split_ifs
      · exact (h0 t _).trans (hg1 t)
      · exact h0 t i
    · dsimp only
      split_ifs with h
      · exact (hg2 t).trans (hz t h)
      · exact le_rfl
    · dsimp only
      split_ifs with h
      · rw [min_eq_right (hi.le.trans (hmanti h))]
        have e : ∑ t, q t * g t = (1 - ϑ) * m l.succ + ϑ * m l.castSucc := by
          simp only [hm, g]
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun t _ => by ring
        rw [e]
        have : ϑ * (m l.castSucc - m l.succ) = c - m l.succ := div_mul_cancel₀ _ hd.ne'
        linarith
      · rw [min_eq_left]
        by_contra hcon
        exact h (hmax i (not_le.1 hcon))
  · push Not at hex
    exact ⟨z, hz, h0, fun _ _ => le_rfl, fun i => (min_eq_left (hex i)).symm⟩

/-- The types in the proof of Proposition 7: a pair of dates, "last" (`inr true`) or "rest" (`inr
false`), with their paths before slack is absorbed. The path of the pair `(i, j)` is `1 / k j` from
date `i` to date `j`, the path "last" is `0` at the last date, and all other entries are `1 / k l`.
-/
noncomputable def pairLadder {n : ℕ} (k : Fin (n + 1) → ℝ) :
    (Fin (n + 1) × Fin (n + 1)) ⊕ Bool → Fin (n + 1) → ℝ
  | .inl r, l => if r.1 ≤ l ∧ l ≤ r.2 then 1 / k r.2 else 1 / k l
  | .inr true, l => if l = Fin.last n then 0 else 1 / k l
  | .inr false, l => 1 / k l

/-- Proposition 7, direction "≥", for arbitrary increasing strikes. -/
theorem exists_market_of_cost {n : ℕ} {k : Fin (n + 1) → ℝ} (hk : StrictMono k) (hk0 : 0 < k 0)
    {F₀ : ℝ} (hF : k 0 < F₀) {V : ℝ}
    (hV : ∀ (s : ℝ) (w : Fin n → ℝ), IsHedge k s w → V ≤ k 0 / (F₀ - k 0) * s + ∑ l, w l)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (M : Market.{u} μ n F₀),
      (∀ i, M.european k i ≤ F₀ - k 0) ∧ (1 - ε) * ((1 + V) * (F₀ - k 0)) ≤ M.american k := by
  have hB : 0 < F₀ - k 0 := by linarith
  have hF0 : 0 < F₀ := hk0.trans hF
  have hpos : ∀ i, 0 < k i := fun i => hk0.trans_le (hk.monotone (Fin.zero_le i))
  obtain ⟨x, hx0, hxz, hx1, hx2, hx3⟩ := exists_dual_weights hk0 hB hV
  set B := F₀ - k 0 with hBdef
  have hinv : ∀ {i j}, i ≤ j → 1 / k j ≤ 1 / k i := fun {i j} h =>
    one_div_le_one_div_of_le (hpos i) (hk.monotone h)
  let q : (Fin (n + 1) × Fin (n + 1)) ⊕ Bool → ℝ := fun t => match t with
    | .inl r => k r.2 * x r / F₀
    | .inr true => B / F₀
    | .inr false => 1 - B / F₀ - (∑ r, k r.2 * x r) / F₀
  have hsum : ∀ f : (Fin (n + 1) × Fin (n + 1)) ⊕ Bool → ℝ,
      ∑ t, f t = ∑ r, f (.inl r) + (f (.inr true) + f (.inr false)) := fun f => by
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
  have hq0 : ∀ t, 0 ≤ q t := by
    rintro (r | _ | _)
    · exact div_nonneg (mul_nonneg (hpos _).le (hx0 r)) hF0.le
    · have : 1 - B / F₀ - (∑ r, k r.2 * x r) / F₀ = (k 0 - ∑ r, k r.2 * x r) / F₀ := by
        rw [hBdef]
        field_simp
        ring
      simp only [q]
      rw [this]
      exact div_nonneg (by linarith) hF0.le
    · exact (div_pos hB hF0).le
  have hq1 : ∑ t, q t = 1 := by
    rw [hsum]
    simp only [q]
    rw [← Finset.sum_div]
    ring
  have hzk : ∀ t i, k i * pairLadder k t i ≤ 1 := by
    intro t i
    have h1 : k i * (1 / k i) = 1 := mul_one_div_cancel (hpos i).ne'
    rcases t with r | _ | _
    · simp only [pairLadder]
      split_ifs with h
      · rw [mul_one_div, div_le_one (hpos _)]
        exact hk.monotone h.2
      · exact h1.le
    · exact h1.le
    · simp only [pairLadder]
      split_ifs
      · rw [mul_zero]
        exact zero_le_one
      · exact h1.le
  have hz0 : ∀ t i, 0 ≤ pairLadder k t i := by
    intro t i
    have h1 := (one_div_pos.2 (hpos i)).le
    rcases t with r | _ | _
    · simp only [pairLadder]
      split_ifs
      · exact (one_div_pos.2 (hpos _)).le
      · exact h1
    · exact h1
    · simp only [pairLadder]
      split_ifs
      · exact le_rfl
      · exact h1
  have hzanti : ∀ t, Antitone (pairLadder k t) := by
    intro t i j hij
    rcases t with r | _ | _
    · simp only [pairLadder]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact hinv (hij.trans h1.2)
      · refine hinv (le_of_lt (not_le.1 fun h3 => h1 ⟨h2.1.trans hij, h3⟩))
      · exact hinv hij
    · exact hinv hij
    · simp only [pairLadder]
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact (one_div_pos.2 (hpos _)).le
      · exact absurd (le_antisymm (Fin.le_last j) (h2 ▸ hij)) h1
      · exact hinv hij
  -- the quotes before slack is absorbed
  have hquote : ∀ i, F₀ * ∑ t, q t * (1 - k i * pairLadder k t i) ≤ B ∧
      (i = Fin.last n → F₀ * ∑ t, q t * (1 - k i * pairLadder k t i) = B) := by
    intro i
    have h1 : k i * (1 / k i) = 1 := mul_one_div_cancel (hpos i).ne'
    have hpair : ∀ r, F₀ * (q (.inl r) * (1 - k i * pairLadder k (.inl r) i)) =
        if r.1 ≤ i ∧ i < r.2 then (k r.2 - k i) * x r else 0 := by
      intro r
      have h2 := (hpos r.2).ne'
      have h3 := hF0.ne'
      simp only [q, pairLadder]
      by_cases h4 : r.1 ≤ i ∧ i < r.2
      · rw [ite_eq_left ⟨h4.1, h4.2.le⟩, ite_eq_left h4]
        field_simp
      · rw [ite_eq_right h4]
        split_ifs with h5
        · have h6 : i = r.2 := by
            by_contra h7
            exact h4 ⟨h5.1, lt_of_le_of_ne h5.2 h7⟩
          rw [← h6, h1]
          ring
        · rw [h1]
          ring
    have hrest : q (.inr false) * (1 - k i * pairLadder k (.inr false) i) = 0 := by
      simp only [pairLadder]
      rw [h1, sub_self, mul_zero]
    rw [hsum, hrest, add_zero, mul_add, Finset.mul_sum, Finset.sum_congr rfl fun r _ => hpair r]
    induction i using Fin.lastCases with
    | last =>
      have e1 : F₀ * (q (.inr true) *
          (1 - k (Fin.last n) * pairLadder k (.inr true) (Fin.last n))) = B := by
        simp only [q, pairLadder, ite_true]
        have := hF0.ne'
        field_simp
        ring
      rw [e1, Finset.sum_eq_zero fun r _ =>
        ite_eq_right fun h => absurd h.2 (not_lt.2 (Fin.le_last _)), zero_add]
      exact ⟨le_rfl, fun _ => rfl⟩
    | cast l =>
      have e1 : q (.inr true) * (1 - k l.castSucc * pairLadder k (.inr true) l.castSucc) = 0 := by
        simp only [pairLadder]
        rw [ite_eq_right (Fin.castSucc_lt_last l).ne, h1, sub_self, mul_zero]
      rw [e1, mul_zero, add_zero]
      exact ⟨hx2 l, fun h => absurd h (Fin.castSucc_lt_last l).ne⟩
  have hexp : ∀ (z : (Fin (n + 1) × Fin (n + 1)) ⊕ Bool → Fin (n + 1) → ℝ) i,
      F₀ * ∑ t, q t * (1 - k i * z t i) = F₀ - k i * (F₀ * ∑ t, q t * z t i) := by
    intro z i
    have : ∑ t, q t * (1 - k i * z t i) = ∑ t, q t - k i * ∑ t, q t * z t i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [this, hq1]
    ring
  have hlast : ∑ t, q t * pairLadder k t (Fin.last n) ≤ 1 / F₀ := by
    have h1 := (hquote (Fin.last n)).2 rfl
    rw [hexp] at h1
    rw [le_div_iff₀ hF0]
    have h2 : k (Fin.last n) * (F₀ * ∑ t, q t * pairLadder k t (Fin.last n)) = k 0 := by linarith
    have h3 : k (Fin.last n) * (F₀ * ∑ t, q t * pairLadder k t (Fin.last n)) ≤ k (Fin.last n) * 1 := by
      rw [h2, mul_one]
      exact hk.monotone (Fin.zero_le _)
    linarith [le_of_mul_le_mul_left h3 (hpos _)]
  obtain ⟨z', hz'a, hz'0, hz'le, hz'm⟩ := exists_truncation hq0 hzanti hz0 hlast
  let u : Fin (n + 1) → ℝ := fun i => k 0 / (F₀ * k i)
  have hu0 : ∀ i, 0 < u i := fun i => div_pos hk0 (mul_pos hF0 (hpos i))
  have hku : ∀ i, k i * u i = k 0 / F₀ := by
    intro i
    have h1 := (hpos i).ne'
    have h2 := hF0.ne'
    simp only [u]
    field_simp
  have hku1 : k 0 / F₀ ≤ 1 := (div_le_one hF0).2 hF.le
  let z : (Fin (n + 1) × Fin (n + 1)) ⊕ Bool → Fin (n + 1) → ℝ := fun t i =>
    (1 - ε) * z' t i + ε * u i
  have h1ε : 0 < 1 - ε := by linarith [hε.2]
  have hmean : ∀ i, F₀ * ∑ t, q t * z t i =
      (1 - ε) * (F₀ * min (∑ t, q t * pairLadder k t i) (1 / F₀)) + ε * (F₀ * u i) := by
    intro i
    have : ∑ t, q t * z t i = (1 - ε) * ∑ t, q t * z' t i + ε * u i * ∑ t, q t := by
      simp only [z]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [this, hz'm, hq1]
    ring
  have hzk' : ∀ t i, k i * z t i ≤ 1 := by
    intro t i
    have h1 : k i * z' t i ≤ 1 := (mul_le_mul_of_nonneg_left (hz'le t i) (hpos i).le).trans (hzk t i)
    have h2 := mul_le_mul_of_nonneg_left h1 h1ε.le
    have h3 := mul_le_mul_of_nonneg_left hku1 hε.1.le
    calc k i * z t i = (1 - ε) * (k i * z' t i) + ε * (k i * u i) := by
          simp only [z]
          ring
      _ ≤ 1 := by
          rw [hku]
          linarith
  have hdata : Ladder.Data F₀ q z := by
    refine ⟨hF0, hq0, hq1, fun t i j hij => ?_, fun t i => ?_, ?_⟩
    · have h1 := mul_le_mul_of_nonneg_left (hz'a t hij) h1ε.le
      have h2 : u j ≤ u i := div_le_div_of_nonneg_left hk0.le (mul_pos hF0 (hpos i))
        (mul_le_mul_of_nonneg_left (hk.monotone hij) hF0.le)
      have h3 := mul_le_mul_of_nonneg_left h2 hε.1.le
      simp only [z]
      linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h1ε.le (hz'0 t i)) (mul_pos hε.1 (hu0 i))
    · rw [hmean]
      have h1 : F₀ * min (∑ t, q t * pairLadder k t 0) (1 / F₀) ≤ 1 :=
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hF0.le).trans_eq (mul_one_div_cancel hF0.ne')
      have h2 : F₀ * u 0 = 1 := by
        have := hF0.ne'
        have := hk0.ne'
        simp only [u]
        field_simp
      have h3 := mul_le_mul_of_nonneg_left h1 h1ε.le
      rw [h2]
      linarith
  obtain ⟨Ω, _, μ, M, hE, hA⟩ := exists_ladder_market.{u} hdata hpos hzk'
  refine ⟨Ω, _, μ, M, fun i => ?_, ?_⟩
  · rw [hE, hexp, hmean]
    have h1 := (hquote i).1
    rw [hexp] at h1
    have h2 : k 0 ≤ k i * (F₀ * min (∑ t, q t * pairLadder k t i) (1 / F₀)) := by
      rcases min_choice (∑ t, q t * pairLadder k t i) (1 / F₀) with h | h
      · rw [h]
        linarith
      · rw [h, mul_one_div_cancel hF0.ne', mul_one]
        exact hk.monotone (Fin.zero_le i)
    have h3 := mul_le_mul_of_nonneg_left h2 h1ε.le
    have h4 : k i * (ε * (F₀ * u i)) = ε * k 0 := by
      calc k i * (ε * (F₀ * u i)) = ε * F₀ * (k i * u i) := by ring
        _ = ε * k 0 := by
            rw [hku, mul_assoc, mul_div_cancel₀ _ hF0.ne']
    rw [mul_add, h4]
    linarith
  · let e : (Fin (n + 1) × Fin (n + 1)) ⊕ Bool → Fin (n + 1) := fun t => match t with
      | .inl r => r.1
      | .inr true => Fin.last n
      | .inr false => 0
    refine le_trans ?_ (hA e)
    have h1 : (1 - ε) * (F₀ * ∑ t, q t * (1 - k (e t) * pairLadder k t (e t))) ≤
        F₀ * ∑ t, q t * (1 - k (e t) * z t (e t)) := by
      rw [mul_left_comm, Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ => ?_) hF0.le
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (hq0 t)
      have h2 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hz'le t (e t)) (hpos (e t)).le) h1ε.le
      have h3 := mul_le_mul_of_nonneg_left hku1 hε.1.le
      have h4 : k (e t) * z t (e t) = (1 - ε) * (k (e t) * z' t (e t)) + ε * (k 0 / F₀) := by
        rw [← hku (e t)]
        simp only [z]
        ring
      rw [h4]
      linarith
    refine le_trans (mul_le_mul_of_nonneg_left ?_ h1ε.le) h1
    have hpair : ∀ r, F₀ * (q (.inl r) * (1 - k r.1 * pairLadder k (.inl r) r.1)) =
        (k r.2 - k r.1) * x r := by
      intro r
      by_cases h : r.1 < r.2
      · simp only [q, pairLadder]
        rw [ite_eq_left ⟨le_rfl, h.le⟩]
        have h2 := (hpos r.2).ne'
        have h3 := hF0.ne'
        field_simp
      · simp only [q, hxz r h]
        ring
    have hl : F₀ * (q (.inr true) * (1 - k (Fin.last n) * pairLadder k (.inr true) (Fin.last n))) =
        B := by
      simp only [q, pairLadder, ite_true]
      have := hF0.ne'
      field_simp
      ring
    have hr : 0 ≤ q (.inr false) * (1 - k 0 * pairLadder k (.inr false) 0) :=
      mul_nonneg (hq0 (.inr false)) (sub_nonneg.2 (hzk (.inr false) 0))
    rw [hsum, mul_add, mul_add, Finset.mul_sum]
    simp only [e]
    rw [Finset.sum_congr rfl fun r _ => hpair r, hl]
    have := mul_nonneg hF0.le hr
    linarith

end AmericanCallSharpCeilingBlackQuotes
