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
# Definitions: dividend schedules, markets, the queue's waiting time and the constant

These are the definitions of `Challenge.lean`, with the same text.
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

end AmericanCallSharpCeilingBlackQuotes
