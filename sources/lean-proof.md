# How the Lean proof follows the written proof

`proof.md` holds the written proof. All 16 compared theorems are proved in the library without a cited result as a hypothesis. This file says where the Lean argument follows the text, where it takes another route, and which Lean theorem stands for each step.

Names below have the prefix `AmericanCallSharpCeilingBlackQuotes.`. Files lie in the folder `AmericanCallSharpCeilingBlackQuotes/`. Lean counts exercise dates from zero, so `k 0` is K_1 and `k (Fin.last n)` is K_N with N = n+1. The text sets K = 1. Lean keeps K and divides the strikes by the last one. `waitTail σ` is y_σ, `waitQuantile σ` is q_σ = T_σ, `bracket a p σ` is a(1−σ) + q_σ(p), and `IsHedge k s w` is the condition (H) together with s ≥ 0 and w ≥ 0.

## Where the Lean proof differs

1. **The queue.** The text quotes the Pollaczek–Khinchine formula. The Lean proof shows that the distribution function of a stationary law satisfies the renewal equation, whose solution is unique, and that `waitingLaw σ` is reproduced by one step of the queue.

2. **Uniqueness in Lemma 1(b).** The text uses Gronwall's lemma. In Lean the map d ↦ ∫_{t−σ}^t d shrinks the supremum by the factor σ < 1 (`renewal_unique`).

3. **Lemma 2.** The text treats t < σ and t ≥ σ separately and uses convexity. In Lean both areas are one integral, ∫_0^t (κ'−y(v))^+ dv (`area_eq`), and h(κ) = y(t−σ) in both cases, because y = 1 on the negative numbers.

4. **Lemma 3.** The text gets a gap δ by compactness and studies a rightmost point. The Lean proof has the explicit gap h(κ) − κ ≥ (1−σ)κ (`exists_area_eq`) and compares T_σ − Q with ε(2−κ) for every ε > 0.

5. **Lemma 4 and the attained minimum.** The Lean proof does not state joint continuity. It proves that the bracket is lower semicontinuous in σ and that q_σ(p) ≥ ln((1−p)/(1−σ)), which tends to infinity as σ → 1. This is enough for the minimum.

6. **Theorem 2(1).** The text finds a critical point and uses convexity (Corollary 9) and a limit in a. The Lean proof has the bound 1 + ln λ ≤ a(1−σ) + q_σ(p) for every σ, from P(W_σ ≤ t) ≤ (1−σ)e^t for t ≥ 0, and equality at σ = 1 − 1/a in the range of the theorem. The boundary case needs no limit. Corollary 9 is not stated.

7. **Lemma 5.** The text uses optional sampling and conditional Jensen at the time τ. The Lean proof splits the expectation over the events {τ = i} and compares calls at two fixed dates on each of these events (`Market.setIntegral_call_le`).

8. **Proposition 7.** The function τ(s) and the equality R = 1 + min[as + τ(s)] are not stated. Lean proves the two halves: every hedge with s ≤ 1 bounds the worst ratio from above (`worstRatio_le_of_hedge`), and every common lower bound for the costs of all hedges bounds it from below (`le_worstRatio`). Duality is proved from Farkas' lemma. The text shows at the start of Section 3 that τ(s) is finite, attained, given by a dual program over a fixed polytope, convex, continuous and nonincreasing on [0,1]. Lean proves none of this about τ. It treats s and the weights w together: `exists_dual_weights` is the duality for the joint program, and `exists_cheapest_hedge` states that αs + Σw_l has a minimum over all hedges, for α > 0 and positive strikes, and that it is reached with s ≤ 1.

9. **The markets of Proposition 7.** The text constructs them with all quotes equal to B = F_0 − K_1, and the remark at the end of Section 3 says that the same steps work for quotes b. Lean constructs them once, for every b with 0 < b < F_0 and b ≥ F_0 − K_1 (`exists_market_of_quotes`), and takes b = B for Proposition 7 (`exists_market_of_cost`).

10. **Many small dividends.** The text proves Proposition 8 with Helly's theorem and then Theorem 1(3) with a compactness argument in s. The Lean proof applies Lemma 3 to a single schedule, with the service time 1 − s − δ/p, where δ bounds the gaps between strikes. The result is an explicit error: the worst ratio is at least M − a(max_i D_i)/(K − Δ) (`sharpConst_sub_le_worstRatio`). Proposition 8 itself is not stated.

11. **Theorem 1(1).** The text chooses b small and adds a type "rest". The Lean proof chooses the weights so that they add up to 1 without it, and the last type has the value 1/(2K_N) at the last date.

12. **Theorem 2(2).** The text minimises the function g over r. The Lean proof uses the inequality ln x ≤ x − 1 at x = ρ(1+θ).

13. **Theorem 4, lower bound.** The text applies Theorem 1(3) to the strikes from p' to 1 and lets M' tend to M. The Lean proof applies the estimate of point 10 directly with p, where δ also bounds p' − p.

14. **The value at S = 102.** The text states it without an argument. The Lean proof gives a lower bound for the bracket at every σ in three ranges of the time, and an upper bound at σ = 1 − 0.0361412.

## Step by step

"Same" means that the Lean theorem proves the step by the argument of the text. "Replaced" means that Lean uses something else in its place, described in the last column.

| Step of `proof.md` | Lean theorem | File | Status |
|---|---|---|---|
| Lemma 1(a), the renewal equation | `waitTail_renewal`, from `waitingLaw_Ioi_eq` | `Renewal.lean` | Same. |
| Lemma 1(a), y continuous, y(0) = σ, limit 0 | `waitTail_continuousOn`, `waitTail_zero`, `waitTail_tendsto` | `Renewal.lean`, `Waiting.lean` | Same facts. |
| Lemma 1(a), y strictly decreasing | `waitTail_antitone` | `Renewal.lean` | Lean proves less: y does not increase. |
| Lemma 1(b), the sum satisfies the equation | `erlangCut_succ_eq`, `erlangSum_succ_eq` | `Erlang.lean` | Same, for partial sums. |
| Lemma 1(b), uniqueness | `renewal_unique` | `Renewal.lean` | Replaced: see point 2. |
| Lemma 1(b) | `waitTail_eq`, and `waitTail_eq_of_le` for t ≤ σ | `Erlang.lean`, `Constant.lean` | Same. |
| Lemma 1(c), existence of θ | `exists_rate` | `Bracket.lean` | Lean proves less: θ exists. Uniqueness is not stated and not needed. |
| Lemma 1(c), the two bounds | `waitTail_lt_exp`, `exp_lt_waitTail`, with `renewal_pos` | `Bracket.lean` | Same. |
| T_σ = 0 on [σ, 1], and y(T_σ(κ)) = κ on (0, σ) | `waitQuantile_eq_zero`, `waitQuantile_pos`, `waitTail_waitQuantile` | `Waiting.lean`, `Area.lean` | Same facts. Continuity and strict decrease of T_σ are not stated. |
| Lemma 2, inequality (1.1) | `area_ge`, with `area_eq`, `integral_sub_waitTail` | `Area.lean` | Replaced: see point 3. |
| Lemma 2, equality at h(κ) | `exists_area_eq` | `Area.lean` | Replaced: see point 3. It states that such a point exists, with the gap of point 4. |
| Lemma 3 | `waitQuantile_le_of_area` | `Area.lean` | Replaced: see point 4. |
| Lemma 4(a) | `waitQuantile_antitoneOn` | `Area.lean` | Lean proves less: only the monotonicity in x. The one in σ is not needed. |
| Lemma 4(b) | `continuousAt_waitTail`, `lowerSemicontinuousOn_bracket` | `Constant.lean` | Replaced: see point 5. |
| Lemma 4(c) | `log_le_waitQuantile` | `Constant.lean` | Replaced by an explicit lower bound. |
| The minimum defining M is attained | `exists_bracket_min`, `sharpConst_isLeast` | `Constant.lean` | Replaced: see point 5. |
| Lemma 5, φ_i(x) ≥ (x−K_i)^+ | `IsHedge.covers`, with `call_affine`, `call_beyond` | `Hedge.lean` | Same. |
| Lemma 5 | `Market.payoff_le_cost`, `Market.american_le_cost` | `Hedge.lean` | Replaced: see point 7. |
| Partial sums and (H') | `tailSum`, `integral_le_sum_quantileWeight` | `Weights.lean`, `Hedge.lean` | Lean does not state (H'). It sums by induction on the later strike. |
| Lemma 6 | `isHedge_quantileWeight` | `Hedge.lean` | Same comparison of the sum with the integral in (1.1). |
| Theorem 3 | `american_le_hedge` | `Hedge.lean` | Same. |
| (2.1) | `Market.american_le_of_hedge`, `Market.american_le_bracket` | `Hedge.lean` | Same. Equal strikes are allowed. |
| Theorem 1(2) | `american_le_sharpConst`, `american_le_sharpConst_mul_black` | `Worst.lean` | Same. |
| Section 3, the properties of τ(s) | `exists_cheapest_hedge`, `exists_dual_weights` | `SemiStatic.lean`, `Primal.lean` | Replaced: see point 8. |
| Proposition 7, "≤" | `worstRatio_le_of_hedge` | `Worst.lean` | Same computation, for one hedge: see point 8. |
| Ladder markets | `Ladder.market`, with `Ladder.sum_event`, `Ladder.info_mono` | `Ladder.lean` | Same market. Its states are "type t, alive for the last time at date d" and "never alive". |
| (3.1), the quotes | `Ladder.market_european` | `Ladder.lean` | Same. |
| (3.1), the American price | `Ladder.le_market_american` | `Ladder.lean` | Lean proves less: for each choice of one exercise date per type, the American price is at least the value of that rule. |
| Duality and (3.2) | `farkas`, `exists_dual`, `exists_dual_weights` | `Duality.lean`, `Primal.lean` | Same content, for a common lower bound V of all costs in place of the minimum: see point 8. The step "replace s > 1 by s = 1" is not needed, because `IsHedge` allows every s ≥ 0. |
| Proposition 7, the types | `pairLadder`, `exists_market_of_quotes` | `Primal.lean` | Same types. Types of weight zero are kept. |
| Proposition 7, absorbing slack | `exists_absorption`, with `exists_mixture` | `Primal.lean` | Same. |
| Proposition 7, "≥" | `exists_market_of_quotes`, `exists_market_of_cost`, `le_worstRatio` | `Primal.lean`, `Worst.lean` | Same construction, for a common lower bound V of the costs of all hedges: see points 8 and 9. |
| (3.3) | `exists_market_of_cost`, from `exists_market_of_quotes` | `Primal.lean` | Replaced. Lean does not state (3.3), and this theorem does not mention the worst ratio R. Let 0 < K_1 < … < K_N, B = F_0 − K_1 > 0 and a = K_1/B. Lean proves, for every common lower bound V of the costs as + Σw_l of all hedges and every ε in (0,1), that some market has all quotes equal to B and an American price of at least (1−ε)(1+V)B. For a schedule with S > K, B is S − K. This is enough for Theorem 4, the one place where the text uses (3.3): see point 13. |
| Theorem 1(1), A ≤ (n+1)𝔹 | `Market.payoff_le_sum`, `Market.american_le_mul_black` | `Prices.lean` | Same. |
| Theorem 1(1), the market | `skipLadder`, `exists_market_of_le_strike` | `LowStock.lean` | Same idea: see point 11. |
| Theorem 1(1) | `worstRatio_of_le_strike` | `LowStock.lean` | Same. |
| Remark at the end of Section 3, what a semi-static superhedge is | `IsSuperhedge`, a definition | `SemiStatic.lean` | Same. The amounts may be negative. |
| The same remark, Lemma 5 gives a superhedge | `IsHedge.isSuperhedge`, with `sum_steps` and `IsHedge.covers` | `SemiStatic.lean`, `Hedge.lean` | Same trades. |
| The same remark, the trades after exercise are needed in general | `exists_untraded_shortfall` | `SemiStatic.lean` | Same, for s = 1 and w = 0. |
| The same remark, F_0 − K_1 ≤ b < F_0 | `Market.equal_quotes_bounds` | `SemiStatic.lean` | Same. |
| The same remark, the cost at equal quotes and its minimum | `superhedge_cost`, `exists_cheapest_hedge` | `SemiStatic.lean` | Same, with the minimum over s and w together: see point 8. |
| The same remark, ladder markets with all quotes equal to b | `exists_market_of_quotes` | `Primal.lean` | Same: see point 9. |
| The same remark, trading F has mean gain 0 | `Market.integral_mul_sub_eq_zero`, `Market.measurable_holding` | `SemiStatic.lean` | Same, for markets on a finite sample space. |
| The same remark, a superhedge costs at least the American price | `Market.american_le_superhedge` | `SemiStatic.lean` | Same, for markets on a finite sample space. |
| The same remark, for equal quotes the cheapest superhedge has this form | `exists_cheapest_superhedge` | `SemiStatic.lean` | Same. |
| Proposition 8 | `sInf_bracket_le_cost` | `Limit.lean` | Replaced: see point 10. |
| Corollary 9 | none | | Not formalized. It is not needed: see point 6. |
| Theorem 1(3) | `sharpConst_sub_le_worstRatio`, `worstRatio_tendsto_sharpConst` | `Worst.lean` | Replaced: see point 10. |
| Theorem 1(4), λ ≤ 1 | `lam_le_bracket`, `sharpConst_eq_one_add_lam`, `worstRatio_dichotomy` | `Constant.lean`, `Worst.lean` | Same argument for the schedules. The value of M is computed separately, from the lower bound for q_σ. |
| Theorem 1(4), λ > 1, minimisers lie above p | `exists_bracket_lt`, `worstRatio_dichotomy` | `Constant.lean`, `Worst.lean` | Same idea, with an explicit σ in place of a derivative. |
| Theorem 1(4), λ > 1, lowering T_1 | `exists_cheaper_hedge`, `worstRatio_dichotomy` | `Worst.lean` | Same. |
| Theorem 2(1) | `one_sub_waitTail_le`, `one_add_log_le_bracket`, `waitQuantile_le_of_le`, `sharpConst_eq_two_add_log` | `Constant.lean` | Replaced: see point 6. |
| (5.1) | `waitQuantile_lt`, `lt_waitQuantile` | `Bracket.lean` | Same. |
| Theorem 2(2), the root | `exists_root`, `sub_log_strictAnti` | `Bracket.lean` | Same facts: the root exists and is unique. |
| Theorem 2(2), upper bound | `exists_bracket_lt_root` | `Bracket.lean` | Same, at the σ that belongs to the root. |
| Theorem 2(2), lower bound | `lt_bracket_of_root` | `Bracket.lean` | Replaced: see point 12. |
| Theorem 2(2) | `sharpConst_bracket` | `Bracket.lean` | From the rows above. |
| Theorem 2(3) | `sqrt_bounds`, `sharpConst_asymptotic` | `Bracket.lean` | Same, with explicit bounds 1−ρ ≤ √(2η) ≤ 1−ρ+η in place of the power series. |
| Theorem 4, the grid | `ContinuousMarket.restrict`, `ContinuousMarket.grid`, `ContinuousMarket.grid_strikes` | `Continuous.lean` | Same, with uniform grids. |
| Theorem 4, the limit of grids | `ContinuousMarket.payoff_le_of_grid`, with `ContinuousMarket.tendsto_grid` | `Continuous.lean` | Same: right-continuity and Fatou's lemma. |
| Theorem 4, upper bound | `ContinuousMarket.american_le_sharpConst` | `Continuous.lean` | Same. |
| Theorem 4, embedding | `embed`, `embed_european_time`, `embed_european_le`, `le_embed_american` | `Continuous.lean` | Same. |
| Theorem 4, choice of times | `exists_times` | `Continuous.lean` | Same. The strikes are equally spaced. |
| Theorem 4, lower bound | `exists_continuous_ratio`, `continuous_dividends` | `Continuous.lean` | Replaced: see point 13. |
| Theorem 4, S ≤ 1 | `continuous_dividends`, from `exists_market_of_le_strike` | `Continuous.lean` | Same. |
| Section 7, S = 105 and D = (5, 5) | `sharpConst_105`, `log_bounds`, `worstRatio_five_five` | `Numerics.lean` | Same hedge. The lower bound combines two constraints of (H), with the multipliers of the text. |
| Section 7, S ≥ 109 | `numerical_values`, from `worstRatio_dichotomy` | `Numerics.lean` | Same. |
| Section 7, the separate program | none | | Not formalized. It is not used in the proof. |
| Closing remark, that the position of Lemma 5 covers the payoff on every path once F is traded after exercise | `IsHedge.isSuperhedge` | `SemiStatic.lean` | Same. No claim uses it. Lemma 5 and Theorem 3 are inequalities between prices. The inequality φ_i(x) ≥ (x−K_i)^+ that the remark quotes is `IsHedge.covers`. |
| Closing remark, the example with the path (95, 0, 0) | `untraded_example` | `SemiStatic.lean` | Same. |

## Parts of `target.md` outside `proof.md`

| Part | Lean theorem | File |
|---|---|---|
| W_σ is the stationary waiting time | `waitingLaw_unique_stationary`, from `eq_waitingLaw_of_stationary` and `nextWait_waitingLaw` | `Queue.lean` |
| The minimum in the definition of q_σ | `waitQuantile_isLeast` | `Waiting.lean` |
| The prices are finite suprema | `american_isLUB`, from `Market.isLUB_american`, `ContinuousMarket.isLUB_american` and `ContinuousMarket.bddAbove_european` | `Prices.lean`, `Continuous.lean` |
| The value at S = 102 | `sharpConst_102`, from `le_bracket_102` and `bracket_102_le` | `Numerics.lean` |
| The main result in one statement | `uniform_black_constant` | `Main.lean` |

## Choices in the statement

- A market has a filtration indexed by the times 0, …, n+1. Time 0 is today, and exercise date i of the text is time i. "Trivial initial information" means that each event known at time 0 has probability 0 or 1.
- The worst ratio is a real supremum. The theorems state that it is the least upper bound of a set of ratios over markets with 𝔹 > 0, so no default value of a supremum is involved. "The supremum is infinite" is stated as "the set of ratios is not bounded above".
- The probability spaces range over an arbitrary universe, and every theorem on markets holds in each of them.
- "The waiting time in the queue" is defined by the law of one step: if a customer waits w and the next one arrives after the time e, the next one waits max(w + σ − e, 0).
