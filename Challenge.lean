/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.ProductMeasure

/-!
# The sharp ratio of an American call to Black's approximation: statements

An American call with strike `K` on a stock with price `S` that pays known cash dividends with total
`Δ < K`, at zero interest rate. Black's approximation is the largest European price over the
exercise dates. This file states how far the American price can exceed it. The proofs in this file
are placeholders.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace AmericanCallSharpCeilingBlackQuotes

/-! ## Dividend schedules and strikes -/

/-- `D 0, …, D (n-1)` are the cash dividends, in order of payment, of a schedule with total `Δ`:
there is at least one dividend, each is positive, and they add up to `Δ`. Only the order of the
payment dates matters for the prices below, since the interest rate is zero. -/
def IsSchedule (Δ : ℝ) {n : ℕ} (D : Fin n → ℝ) : Prop :=
  0 < n ∧ (∀ l, 0 < D l) ∧ ∑ l, D l = Δ

/-- The strike at exercise date `i`: `K` minus the dividends that are still to be paid then.
Exercise dates are numbered `0, …, n`. Date `i < n` is just before dividend `i` is paid, so
dividends `i, …, n-1` are outstanding, and date `n` is expiry, where the strike is `K`.
In the notation of the source this is `K_{i+1}`. -/
noncomputable def strike (K : ℝ) {n : ℕ} (D : Fin n → ℝ) (i : Fin (n + 1)) : ℝ :=
  K - ∑ l : Fin n, if i ≤ l.castSucc then D l else 0

/-! ## Markets with finitely many exercise dates -/

/-- A market on the probability space `(Ω, μ)` with `n + 1` exercise dates and initial value `F₀`: a
filtration with trivial information at time `0` and a martingale that is nonnegative (almost surely)
and starts at the constant `F₀`. The time index `0` is today, and exercise date `i` (numbered from
`0`) is the time index `i + 1`. The process is the stock price minus the dividends still to be
paid. The filtration may be larger than the one the process generates. -/
structure Market.{u} {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) (n : ℕ) (F₀ : ℝ) where
  /-- The pricing measure is a probability measure. -/
  prob : IsProbabilityMeasure μ
  /-- The information available at each time. -/
  ℱ : Filtration (Fin (n + 2)) mΩ
  /-- The stock price minus the dividends still to be paid. -/
  F : Fin (n + 2) → Ω → ℝ
  /-- The process is a martingale. -/
  martingale : Martingale F ℱ μ
  /-- The process is nonnegative. -/
  nonneg : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ F i ω
  /-- Nothing is known at time `0`. -/
  trivial_init : ∀ s : Set Ω, MeasurableSet[ℱ 0] s → μ s = 0 ∨ μ s = 1
  /-- The process starts at `F₀`. -/
  start : ∀ᵐ ω ∂μ, F 0 ω = F₀

namespace Market

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {F₀ : ℝ}

/-- An exercise rule: a stopping time with values in the exercise dates `0, …, n`. Whether to
exercise at or before date `i` is decided by the information available at that date. -/
def IsExerciseRule (M : Market.{u} μ n F₀) (τ : Ω → Fin (n + 1)) : Prop :=
  ∀ i : Fin (n + 1), MeasurableSet[M.ℱ i.succ] {ω | τ ω ≤ i}

/-- The price of the European call that is exercised at date `i` against the strike `k i`. -/
noncomputable def european (M : Market.{u} μ n F₀) (k : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  ∫ ω, max (M.F i.succ ω - k i) 0 ∂μ

/-- The value of the American call under the exercise rule `τ`. -/
noncomputable def payoff (M : Market.{u} μ n F₀) (k : Fin (n + 1) → ℝ) (τ : Ω → Fin (n + 1)) : ℝ :=
  ∫ ω, max (M.F (τ ω).succ ω - k (τ ω)) 0 ∂μ

/-- The American call price: the supremum of the value over all exercise rules. -/
noncomputable def american (M : Market.{u} μ n F₀) (k : Fin (n + 1) → ℝ) : ℝ :=
  sSup {x | ∃ τ : Ω → Fin (n + 1), M.IsExerciseRule τ ∧ x = M.payoff k τ}

/-- Black's approximation: the largest European price over the exercise dates. -/
noncomputable def black (M : Market.{u} μ n F₀) (k : Fin (n + 1) → ℝ) : ℝ :=
  ⨆ i, M.european k i

end Market

/-- All ratios American price / Black's approximation for strike `K`, stock price `S` and the
schedule `D` with total `Δ`, over all markets in which Black's approximation is positive. -/
def ratioSet.{u} (K S Δ : ℝ) {n : ℕ} (D : Fin n → ℝ) : Set ℝ :=
  {r | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (M : Market.{u} μ n (S - Δ)),
    0 < M.black (strike K D) ∧ r = M.american (strike K D) / M.black (strike K D)}

/-- The worst ratio `R(D)` for one schedule: the supremum of `ratioSet`. -/
noncomputable def worstRatio.{u} (K S Δ : ℝ) {n : ℕ} (D : Fin n → ℝ) : ℝ :=
  sSup (ratioSet.{u} K S Δ D)

/-- All ratios American price / Black's approximation over every number of dividends, every schedule
with total `Δ`, and every market in which Black's approximation is positive. -/
def allRatios.{u} (K S Δ : ℝ) : Set ℝ :=
  {r | ∃ (n : ℕ) (D : Fin n → ℝ), IsSchedule Δ D ∧ r ∈ ratioSet.{u} K S Δ D}

/-! ## The waiting time in the queue -/

/-- The geometric law `P(N = k) = (1 - σ) σ ^ k`, `k = 0, 1, …`. -/
noncomputable def geometricLaw (σ : ℝ) : Measure ℕ :=
  Measure.sum fun k : ℕ => ENNReal.ofReal ((1 - σ) * σ ^ k) • Measure.dirac k

/-- The law of `W_σ = σ (U_0 + … + U_{N-1})`, where `U_0, U_1, …` are independent and uniform on
`[0, 1]` and `N` is independent of them with law `geometricLaw σ`. -/
noncomputable def waitingLaw (σ : ℝ) : Measure ℝ :=
  ((geometricLaw σ).prod (Measure.infinitePi fun _ : ℕ => (volume : Measure unitInterval))).map
    fun x => σ * ∑ i ∈ Finset.range x.1, (x.2 i : ℝ)

/-- One step of the single-server queue with Poisson arrivals at rate `1`, deterministic service
time `σ` and service in order of arrival (the M/D/1 queue). If a customer waits `w ~ π` before
service and the next customer arrives after an independent exponential time `e` of rate `1`, the
next customer waits `max (w + σ - e) 0`. This is the law of that waiting time. -/
noncomputable def nextWait (σ : ℝ) (π : Measure ℝ) : Measure ℝ :=
  (π.prod (ProbabilityTheory.expMeasure 1)).map fun x => max (x.1 + σ - x.2) 0

/-- The tail `P(W_σ > t)`. -/
noncomputable def waitTail (σ t : ℝ) : ℝ :=
  (waitingLaw σ).real (Set.Ioi t)

/-- The upper quantile `q_σ(x)`: the least `t ≥ 0` with `P(W_σ > t) ≤ x`. -/
noncomputable def waitQuantile (σ x : ℝ) : ℝ :=
  sInf {t | 0 ≤ t ∧ waitTail σ t ≤ x}

/-! ## The constant -/

/-- `a (1 - σ) + q_σ(p)` with `a = (K - Δ) / (S - K)` and `p = 1 - Δ / K`. -/
noncomputable def sharpBracket (K S Δ σ : ℝ) : ℝ :=
  (K - Δ) / (S - K) * (1 - σ) + waitQuantile σ (1 - Δ / K)

/-- The constant `M(K, S, Δ) = 1 + min_{0 ≤ σ < 1} [a (1 - σ) + q_σ(p)]`, used for `S > K`. -/
noncomputable def sharpConst (K S Δ : ℝ) : ℝ :=
  1 + sInf (sharpBracket K S Δ '' Set.Ico 0 1)

/-- The parameter `λ = Δ (K - Δ) / (K (S - K))`, used for `S > K`. -/
noncomputable def lam (K S Δ : ℝ) : ℝ :=
  Δ * (K - Δ) / (K * (S - K))

/-- The number of European calls of date `i < n` in the hedge with parameter `σ`:
`q_σ(K_i / K) - q_σ(K_{i+1} / K)` for consecutive strikes. It depends on `K`, `σ` and the schedule
only. -/
noncomputable def hedgeWeight (K : ℝ) {n : ℕ} (D : Fin n → ℝ) (σ : ℝ) (i : Fin n) : ℝ :=
  waitQuantile σ (strike K D i.castSucc / K) - waitQuantile σ (strike K D i.succ / K)

/-! ## Dividends paid continuously -/

/-- `k t`, `0 ≤ t ≤ T`, is `K` minus the dividends still to be paid after time `t`, for dividends
with total `Δ` paid continuously: `k` is continuous and nondecreasing on `[0, T]`, from `K - Δ` to
`K`. -/
def IsProfile (K Δ T : ℝ) (k : ℝ → ℝ) : Prop :=
  ContinuousOn k (Set.Icc 0 T) ∧ MonotoneOn k (Set.Icc 0 T) ∧ k 0 = K - Δ ∧ k T = K

/-- A market on the probability space `(Ω, μ)` in continuous time `[0, T]` with initial value `F₀`:
a filtration with trivial information at time `0` and a martingale that is nonnegative and
right-continuous (both almost surely) and starts at the constant `F₀`. -/
structure ContinuousMarket.{u} {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
    (T F₀ : ℝ) where
  /-- The pricing measure is a probability measure. -/
  prob : IsProbabilityMeasure μ
  /-- The information available at each time. -/
  ℱ : Filtration (Set.Icc (0 : ℝ) T) mΩ
  /-- The stock price minus the dividends still to be paid. -/
  F : Set.Icc (0 : ℝ) T → Ω → ℝ
  /-- The process is a martingale. -/
  martingale : Martingale F ℱ μ
  /-- The process is nonnegative. -/
  nonneg : ∀ t, ∀ᵐ ω ∂μ, 0 ≤ F t ω
  /-- The paths are right-continuous. -/
  right_continuous : ∀ᵐ ω ∂μ, ∀ t, ContinuousWithinAt (fun s => F s ω) (Set.Ici t) t
  /-- Nothing is known at time `0`. -/
  trivial_init : ∀ t : Set.Icc (0 : ℝ) T, (t : ℝ) = 0 →
    ∀ s : Set Ω, MeasurableSet[ℱ t] s → μ s = 0 ∨ μ s = 1
  /-- The process starts at `F₀`. -/
  start : ∀ t : Set.Icc (0 : ℝ) T, (t : ℝ) = 0 → ∀ᵐ ω ∂μ, F t ω = F₀

namespace ContinuousMarket

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {T F₀ : ℝ}

/-- An exercise rule: a stopping time with values in `[0, T]`. -/
def IsExerciseRule (M : ContinuousMarket.{u} μ T F₀) (τ : Ω → Set.Icc (0 : ℝ) T) : Prop :=
  ∀ t, MeasurableSet[M.ℱ t] {ω | τ ω ≤ t}

/-- The price of the European call that is exercised at time `t` against the strike `k t`. -/
noncomputable def european (M : ContinuousMarket.{u} μ T F₀) (k : ℝ → ℝ)
    (t : Set.Icc (0 : ℝ) T) : ℝ :=
  ∫ ω, max (M.F t ω - k t) 0 ∂μ

/-- The value of the American call under the exercise rule `τ`. -/
noncomputable def payoff (M : ContinuousMarket.{u} μ T F₀) (k : ℝ → ℝ)
    (τ : Ω → Set.Icc (0 : ℝ) T) : ℝ :=
  ∫ ω, max (M.F (τ ω) ω - k (τ ω)) 0 ∂μ

/-- The American call price: the supremum of the value over all exercise rules. -/
noncomputable def american (M : ContinuousMarket.{u} μ T F₀) (k : ℝ → ℝ) : ℝ :=
  sSup {x | ∃ τ : Ω → Set.Icc (0 : ℝ) T, M.IsExerciseRule τ ∧ x = M.payoff k τ}

/-- Black's approximation: the supremum of the European prices over all times in `[0, T]`. -/
noncomputable def black (M : ContinuousMarket.{u} μ T F₀) (k : ℝ → ℝ) : ℝ :=
  ⨆ t, M.european k t

end ContinuousMarket

/-- All ratios American price / Black's approximation for the strikes `k`, stock price `S` and
total dividend `Δ`, over all markets on `[0, T]` in which Black's approximation is positive. -/
def continuousRatioSet.{u} (S Δ T : ℝ) (k : ℝ → ℝ) : Set ℝ :=
  {r | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω)
    (M : ContinuousMarket.{u} μ T (S - Δ)), 0 < M.black k ∧ r = M.american k / M.black k}

/-! ## The waiting time and the constant are well defined -/

/-- **Pollaczek–Khinchine formula for the M/D/1 queue.** For arrival rate `1` and service time
`0 ≤ σ < 1`, `waitingLaw σ` is a probability law, and it is the only stationary law of the waiting
time: a probability law `π` is reproduced by one step of the queue exactly when it is
`waitingLaw σ`. -/
theorem waitingLaw_unique_stationary (σ : ℝ) (hσ : σ ∈ Set.Ico (0 : ℝ) 1) :
    IsProbabilityMeasure (waitingLaw σ) ∧
      ∀ π : Measure ℝ, IsProbabilityMeasure π → (nextWait σ π = π ↔ π = waitingLaw σ) := by
  sorry

/-- **Erlang's formula** for the tail of the waiting time, `0 < σ < 1` and `t ≥ 0`. The sum runs
over the integers `0 ≤ k ≤ t / σ`. -/
theorem waitTail_eq (σ t : ℝ) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) (ht : 0 ≤ t) :
    waitTail σ t = 1 - (1 - σ) * ∑ k ∈ Finset.range (⌊t / σ⌋₊ + 1),
      (-1 : ℝ) ^ k * (t - k * σ) ^ k * Real.exp (t - k * σ) / (k.factorial : ℝ) := by
  sorry

/-- The minimum that defines the quantile `q_σ(x)` is attained, for `0 ≤ σ < 1` and
`0 < x ≤ 1`. -/
theorem waitQuantile_isLeast (σ x : ℝ) (hσ : σ ∈ Set.Ico (0 : ℝ) 1) (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    IsLeast {t | 0 ≤ t ∧ waitTail σ t ≤ x} (waitQuantile σ x) := by
  sorry

/-- The minimum over `0 ≤ σ < 1` that defines the constant `M` is attained, for `S > K`. -/
theorem sharpConst_isLeast (K S Δ : ℝ) (hΔ : 0 < Δ) (hΔK : Δ < K) (hS : K < S) :
    IsLeast (sharpBracket K S Δ '' Set.Ico 0 1) (sharpConst K S Δ - 1) := by
  sorry

/-- The American price is a finite supremum: it is the least upper bound of the values of the
exercise rules, in every market with finitely many exercise dates and arbitrary strikes, and in
every market in continuous time whose strikes are a profile for a total `0 < Δ < K` on `[0, T]`,
`T > 0`. For such a profile the European prices are bounded, so their supremum is finite too. -/
theorem american_isLUB.{u} :
    (∀ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (n : ℕ) (F₀ : ℝ)
        (M : Market.{u} μ n F₀) (k : Fin (n + 1) → ℝ),
      IsLUB {x | ∃ τ : Ω → Fin (n + 1), M.IsExerciseRule τ ∧ x = M.payoff k τ}
        (M.american k)) ∧
    (∀ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (K Δ T F₀ : ℝ) (k : ℝ → ℝ)
        (M : ContinuousMarket.{u} μ T F₀),
      0 < Δ → Δ < K → 0 < T → IsProfile K Δ T k →
      IsLUB {x | ∃ τ : Ω → Set.Icc (0 : ℝ) T, M.IsExerciseRule τ ∧ x = M.payoff k τ}
        (M.american k) ∧
      BddAbove (Set.range (M.european k))) := by
  sorry

/-! ## Theorem 1: the sharp ratio over any number of dividends -/

/-- **Theorem 1(1).** If `S ≤ K`, the worst ratio is `n + 1` for every schedule of `n` dividends, so
no bound independent of the number of dividends exists. -/
theorem worstRatio_of_le_strike.{u} (K S Δ : ℝ) (hΔ : 0 < Δ) (hΔK : Δ < K) (hΔS : Δ < S)
    (hS : S ≤ K) :
    (∀ (n : ℕ) (D : Fin n → ℝ), IsSchedule Δ D →
      IsLUB (ratioSet.{u} K S Δ D) (n + 1) ∧ worstRatio.{u} K S Δ D = n + 1) ∧
    ¬ BddAbove (allRatios.{u} K S Δ) := by
  sorry

/-- **Theorem 1(2).** If `S > K`, the American price is at most `M` times Black's approximation, for
every number of dividends, every schedule with total `Δ` and every market. Black's approximation is
positive in every such market, and `worstRatio` is the least upper bound of the ratios. -/
theorem american_le_sharpConst_mul_black.{u} (K S Δ : ℝ) (hΔ : 0 < Δ) (hΔK : Δ < K) (hS : K < S)
    (n : ℕ) (D : Fin n → ℝ) (hD : IsSchedule Δ D) :
    (∀ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (M : Market.{u} μ n (S - Δ)),
      0 < M.black (strike K D) ∧
      M.american (strike K D) ≤ sharpConst K S Δ * M.black (strike K D)) ∧
    IsLUB (ratioSet.{u} K S Δ D) (worstRatio.{u} K S Δ D) := by
  sorry

/-- **Theorem 1(3).** If `S > K`, the worst ratio tends to `M` along every sequence of schedules
with total `Δ` whose largest dividend tends to `0`. The number of dividends may vary along the sequence.
Hence `M` is the supremum of the ratio over all numbers of dividends, all schedules with total `Δ`
and all markets. -/
theorem worstRatio_tendsto_sharpConst.{u} (K S Δ : ℝ) (hΔ : 0 < Δ) (hΔK : Δ < K) (hS : K < S) :
    (∀ (n : ℕ → ℕ) (D : (m : ℕ) → Fin (n m) → ℝ), (∀ m, IsSchedule Δ (D m)) →
      Tendsto (fun m => ⨆ l, D m l) atTop (𝓝 0) →
      Tendsto (fun m => worstRatio.{u} K S Δ (D m)) atTop (𝓝 (sharpConst K S Δ))) ∧
    IsLUB (allRatios.{u} K S Δ) (sharpConst K S Δ) := by
  sorry

/-- **Theorem 1(4).** Let `S > K`. If `λ ≤ 1`, the worst ratio of every schedule with total `Δ` is
`M = 1 + λ`. If `λ > 1`, the worst ratio of every schedule with total `Δ` is strictly below `M`. -/
theorem worstRatio_dichotomy.{u} (K S Δ : ℝ) (hΔ : 0 < Δ) (hΔK : Δ < K) (hS : K < S) :
    (lam K S Δ ≤ 1 → sharpConst K S Δ = 1 + lam K S Δ ∧
      ∀ (n : ℕ) (D : Fin n → ℝ), IsSchedule Δ D →
        worstRatio.{u} K S Δ D = sharpConst K S Δ) ∧
    (1 < lam K S Δ → ∀ (n : ℕ) (D : Fin n → ℝ), IsSchedule Δ D →
      worstRatio.{u} K S Δ D < sharpConst K S Δ) := by
  sorry

/-! ## Theorem 2: closed forms and size of the constant -/

/-- **Theorem 2(1).** For `S > K`, if `λ ≥ 1` and `ln λ ≤ 1 - 1/a = 1 - (S - K)/(K - Δ)`, then
`M = 2 + ln λ`. -/
theorem sharpConst_eq_two_add_log (K S Δ : ℝ) (hΔ : 0 < Δ) (hΔK : Δ < K) (hS : K < S)
    (h1 : 1 ≤ lam K S Δ) (h2 : Real.log (lam K S Δ) ≤ 1 - (S - K) / (K - Δ)) :
    sharpConst K S Δ = 2 + Real.log (lam K S Δ) := by
  sorry

/-- **Theorem 2(2).** For `S > K`, with `a = (K - Δ)/(S - K)` and `p = 1 - Δ/K`, the equation
`ρ - 1 - ln ρ = ln(1/p)/a` has exactly one root `ρ` in `(0, 1)`, and `G - 1 < M < G` for
`G = 1 + a (1 - ρ)`. -/
theorem sharpConst_bracket (K S Δ : ℝ) (hΔ : 0 < Δ) (hΔK : Δ < K) (hS : K < S) :
    ∃ ρ : ℝ, (ρ ∈ Set.Ioo (0 : ℝ) 1 ∧
        ρ - 1 - Real.log ρ = Real.log (1 / (1 - Δ / K)) / ((K - Δ) / (S - K))) ∧
      (∀ ρ' ∈ Set.Ioo (0 : ℝ) 1,
        ρ' - 1 - Real.log ρ' = Real.log (1 / (1 - Δ / K)) / ((K - Δ) / (S - K)) → ρ' = ρ) ∧
      (1 + (K - Δ) / (S - K) * (1 - ρ)) - 1 < sharpConst K S Δ ∧
      sharpConst K S Δ < 1 + (K - Δ) / (S - K) * (1 - ρ) := by
  sorry

/-- **Theorem 2(3).** For fixed `K` and `Δ`, as `S` decreases to `K`,
`M = √(2 (K - Δ) ln(K/(K - Δ)) / (S - K)) + O(1)`. -/
theorem sharpConst_asymptotic (K Δ : ℝ) (hΔ : 0 < Δ) (hΔK : Δ < K) :
    (fun S : ℝ => sharpConst K S Δ -
        Real.sqrt (2 * (K - Δ) * Real.log (K / (K - Δ)) / (S - K)))
      =O[𝓝[>] K] fun _ => (1 : ℝ) := by
  sorry

/-! ## Theorem 3: the hedge behind the bound -/

/-- **Theorem 3.** For every `S > Δ`, every schedule with total `Δ`, every market and every
`0 < σ < 1`, the American price is at most the cost `(1 - σ) F₀ + σ E_{n+1} + ∑ w_i E_i` of a hedge
with the stock and European calls, where `F₀ = S - Δ` and `w_i = hedgeWeight K D σ i`. All
coefficients are nonnegative. -/
theorem american_le_hedge.{u} (K S Δ : ℝ) (hΔ : 0 < Δ) (hΔK : Δ < K) (hΔS : Δ < S)
    (n : ℕ) (D : Fin n → ℝ) (hD : IsSchedule Δ D) (σ : ℝ) (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (M : Market.{u} μ n (S - Δ)),
      M.american (strike K D) ≤
      (1 - σ) * (S - Δ) + σ * M.european (strike K D) (Fin.last n) +
        ∑ i : Fin n, hedgeWeight K D σ i * M.european (strike K D) i.castSucc) ∧
    0 ≤ 1 - σ ∧ 0 ≤ σ ∧ ∀ i, 0 ≤ hedgeWeight K D σ i := by
  sorry

/-! ## Theorem 4: dividends paid continuously -/

/-- **Theorem 4.** Let dividends with total `Δ` be paid continuously along the profile `k`, and let
exercise be allowed at every time in `[0, T]`. The supremum of the ratio over all markets in which
Black's approximation is positive is `M(K, S, Δ)` if `S > K`, and `+∞` if `S ≤ K`. So it does not
depend on the profile beyond its total. -/
theorem continuous_dividends.{u} (K S Δ T : ℝ) (k : ℝ → ℝ) (hΔ : 0 < Δ) (hΔK : Δ < K)
    (hΔS : Δ < S) (hT : 0 < T) (hk : IsProfile K Δ T k) :
    (K < S → IsLUB (continuousRatioSet.{u} S Δ T k) (sharpConst K S Δ)) ∧
    (S ≤ K → ¬ BddAbove (continuousRatioSet.{u} S Δ T k)) := by
  sorry

/-! ## Numerical values -/

/-- **The printed values** for `K = 100`, `Δ = 10`. At `S = 105`: `p = 0.9`, `a = 18`, `λ = 1.8`,
`M = 2 + ln 1.8 ≈ 2.587787`, and the dividends `(5, 5)` have worst ratio `12/5`. At `S = 102`:
`M ≈ 3.678244`, and the second condition of Theorem 2(1) fails. For `S ≥ 109`:
`M = 1 + 9/(S - 100)`, and every schedule has this same worst ratio. The decimals are correct to
within `5 · 10⁻⁷`. -/
theorem numerical_values.{u} :
    ((1 : ℝ) - 10 / 100 = 0.9 ∧ ((100 : ℝ) - 10) / (105 - 100) = 18 ∧ lam 100 105 10 = 1.8 ∧
      sharpConst 100 105 10 = 2 + Real.log 1.8 ∧
      |sharpConst 100 105 10 - 2.587787| < 5 * (10 : ℝ)⁻¹ ^ 7 ∧
      IsLUB (ratioSet.{u} 100 105 10 ![5, 5]) (12 / 5)) ∧
    (|sharpConst 100 102 10 - 3.678244| < 5 * (10 : ℝ)⁻¹ ^ 7 ∧
      ¬ Real.log (lam 100 102 10) ≤ 1 - (102 - 100) / (100 - 10)) ∧
    ∀ S : ℝ, 109 ≤ S → sharpConst 100 S 10 = 1 + 9 / (S - 100) ∧
      ∀ (n : ℕ) (D : Fin n → ℝ), IsSchedule 10 D →
        IsLUB (ratioSet.{u} 100 S 10 D) (1 + 9 / (S - 100)) := by
  sorry

/-! ## The main result -/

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
  sorry

end AmericanCallSharpCeilingBlackQuotes
