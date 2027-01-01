# Black's approximation with any number of dividends (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Black's approximation prices an American call on a stock with known cash dividends by the largest European call price over its exercise dates. Fix the total of the dividends, below the strike and below the stock price. This package proves in Lean 4 that one finite constant bounds the American price by a multiple of Black's approximation for every number of dividends with this total exactly when the stock price exceeds the strike, and it determines the best constant in that case. Companion page: https://mathdiscoveries.org/results/black-approximation-any-number-dividends

## The model

- The interest rate is zero. The call has strike K. There are n ≥ 1 dividends D_1, …, D_n. They are positive, known in advance, and their total Δ is below K. The stock price today is S > Δ.
- The call can be exercised just before each dividend and at expiry. Exercise date i has the strike K_i = K − (D_i + … + D_n), and K_{n+1} = K.
- A market is any probability space with a filtration, trivial initial information, and a nonnegative martingale that starts at F_0 = S − Δ. Its values F_1, …, F_{n+1} are the stock prices net of unpaid dividends at the exercise dates.
- The European prices are E_i = 𝔼[(F_i − K_i)^+]. Black's approximation 𝔹 is the largest of them. The American price A is the supremum of 𝔼[(F_τ − K_τ)^+] over stopping times τ with values in the exercise dates.

The ratio is A/𝔹, over markets with 𝔹 > 0. The worst ratio of a schedule is the supremum of the ratio over these markets.

## The constant

For S > K put p = 1 − Δ/K, a = (K − Δ)/(S − K) and λ = Δ(K − Δ)/(K(S − K)). For 0 ≤ σ < 1 let W_σ be the stationary waiting time in the queue with one server, Poisson arrivals at rate 1 and service time σ. For 0 < x ≤ 1 let q_σ(x) be the least t ≥ 0 with P(W_σ > t) ≤ x. The constant is

M = 1 + min over 0 ≤ σ < 1 of a(1 − σ) + q_σ(p).

## What is proved

| Compared theorem | Content |
|---|---|
| `uniform_black_constant` | For 0 < Δ < K and S > Δ, the ratio is bounded over all numbers of dividends, schedules with total Δ and markets if and only if S > K. Then its least upper bound is M, written as the attained minimum over 0 ≤ σ < 1. The quantile in it belongs to the only stationary waiting-time law of the queue. At S = 105, K = 100, Δ = 10 the constant is 2 + ln 1.8, within 0.005 of 2.59. |
| `waitingLaw_unique_stationary` | For 0 ≤ σ < 1 the law of σ(U_1 + … + U_N), with P(N = k) = (1 − σ)σ^k for k ≥ 0 and U_i uniform on [0, 1], all independent, is a probability law and is the only stationary law of the waiting time in the queue with Poisson arrivals at rate 1 and service time σ. |
| `waitTail_eq` | Erlang's formula for the tail of the waiting time, for 0 < σ < 1 and t ≥ 0. |
| `waitQuantile_isLeast` | For 0 ≤ σ < 1 and 0 < x ≤ 1, the quantile q_σ(x) is the least t ≥ 0 that the waiting time exceeds with probability at most x. |
| `sharpConst_isLeast` | For 0 < Δ < K and S > K, the minimum in the constant M = 1 + min over 0 ≤ σ < 1 of a(1 − σ) + q_σ(p), with a = (K − Δ)/(S − K) and p = 1 − Δ/K, is attained. |
| `american_isLUB` | The American price is a finite supremum in every market with finitely many exercise dates, and in every market in continuous time whose strike function on [0, T], T > 0, is continuous and nondecreasing from K − Δ to K, 0 < Δ < K. For such strikes the European prices are bounded. |
| `worstRatio_of_le_strike` | For 0 < Δ < K and Δ < S ≤ K, the least upper bound of the ratio is n + 1 for every schedule of n dividends with total Δ, and no bound holds for all numbers of dividends. |
| `american_le_sharpConst_mul_black` | For 0 < Δ < K and S > K, every market with a schedule of total Δ has a positive Black value and an American price of at most M times it. The worst ratio is the least upper bound of the ratios. |
| `worstRatio_tendsto_sharpConst` | For 0 < Δ < K and S > K, the worst ratio tends to M along every sequence of schedules with total Δ whose largest dividend tends to 0, and M is the least upper bound of the ratio over all numbers of dividends, schedules with total Δ and markets. |
| `worstRatio_dichotomy` | For 0 < Δ < K, S > K and λ = Δ(K − Δ)/(K(S − K)): if λ ≤ 1, then M = 1 + λ is the worst ratio of every schedule with total Δ. If λ > 1, the worst ratio of every schedule with total Δ is below M. |
| `sharpConst_eq_two_add_log` | For 0 < Δ < K, S > K and λ = Δ(K − Δ)/(K(S − K)), if λ ≥ 1 and ln λ ≤ 1 − (S − K)/(K − Δ), then M = 2 + ln λ. |
| `sharpConst_bracket` | For 0 < Δ < K, S > K, a = (K − Δ)/(S − K) and p = 1 − Δ/K, the equation ρ − 1 − ln ρ = ln(1/p)/a has exactly one root in (0, 1), and G − 1 < M < G for G = 1 + a(1 − ρ). |
| `sharpConst_asymptotic` | For fixed 0 < Δ < K, as S decreases to K, M = √(2(K − Δ) ln(K/(K − Δ))/(S − K)) + O(1). |
| `american_le_hedge` | For 0 < Δ < K, S > Δ, every schedule with total Δ, every market and every 0 < σ < 1, the American price is at most (1 − σ)F_0 + σE_{n+1} + ∑ w_i E_i, where w_i = q_σ(K_i/K) − q_σ(K_{i+1}/K). All coefficients are nonnegative. |
| `continuous_dividends` | For 0 < Δ < K, S > Δ, T > 0 and a continuous nondecreasing strike function on [0, T] from K − Δ to K, the least upper bound of the ratio over markets in continuous time with a positive Black value is M if S > K. If S ≤ K, the ratio is unbounded. |
| `numerical_values` | For K = 100 and Δ = 10: M = 2 + ln 1.8 ≈ 2.587787 at S = 105, where the dividends (5, 5) have worst ratio 12/5. M ≈ 3.678244 at S = 102, where the second condition of the logarithmic formula fails. For S ≥ 109, M = 1 + 9/(S − 100) is the worst ratio of every schedule with total 10. The decimals are within 5·10⁻⁷. |

All names have the prefix `AmericanCallSharpCeilingBlackQuotes.`. The library uses no external hypothesis, no `sorry` and no `native_decide`, and its theorems depend on no axioms other than `propext`, `Classical.choice` and `Quot.sound`. The only `sorry` placeholders are the 16 statements in `Challenge.lean`, which the comparison needs.

## Files

- `Challenge.lean`, `Solution.lean`, `comparator.json`: the 16 statements, the module that supplies their proofs, and the configuration of the comparison.
- `AmericanCallSharpCeilingBlackQuotes/Defs.lean`: the definitions, the same as in `Challenge.lean`. The files named below are in the same folder.
- `Waiting.lean`, `Renewal.lean`, `Erlang.lean`, `Queue.lean`: the waiting-time law, its renewal equation, Erlang's formula, and the stationary law of the queue.
- `Area.lean`: the area identity for the quantile function and its property as the least nonnegative nonincreasing solution.
- `Constant.lean`, `Bracket.lean`: the attained minimum, the logarithmic formula, the elementary bracket and the asymptotic size of the constant.
- `Weights.lean`, `Prices.lean`, `Hedge.lean`: strikes and hedge weights, first facts about prices, and the hedge inequality.
- `Duality.lean`, `Ladder.lean`, `LowStock.lean`, `Primal.lean`: duality for finite linear programs, and the markets that reach the ratio n + 1 for S ≤ K and come arbitrarily close to the worst ratio of a schedule for S > K.
- `SemiStatic.lean`: the remark at the end of Section 3 of `sources/proof.md`. `american_le_hedge` is an inequality between prices. Its position covers the payoff on every nonnegative path once the stock is also traded after exercise. If all European prices of a market are equal and positive, some position in the stock and the calls that satisfies the covering condition (H) is, with such trades, a cheapest semi-static superhedge. No compared theorem uses this file.
- `Limit.lean`, `Worst.lean`, `Continuous.lean`: many small dividends, the worst ratio for S > K, and dividends paid continuously.
- `Numerics.lean`, `Main.lean`: the printed values and the main theorem.
- `TestMarkets.lean`, `Sanity.lean`: two test markets and 77 checks. The checks give values that satisfy the hypotheses of the compared theorems, and for each definition a test that holds and a test that fails.
- `Verify.lean`: prints the axioms of 357 explicitly listed declarations of the library. These are 337 theorems and proof instances, and the 20 fields of its structures that state a property. Equation lemmas that Lean generates for definitions, such as `geometricLaw.eq_1`, are not listed. The 337 include the 77 checks.
- `sources/target.md`, `sources/proof.md`: the statement and the written proof. `sources/lean-proof.md` shows step by step which Lean theorem proves or replaces each part of the written proof. `sources/litsearch.md` is the literature search.
- Note on `sources/litsearch.md`: Restatement A extends the bound to continuous strike functions k. In continuous time it requires that the nonnegative martingale F have almost surely right-continuous paths, as `ContinuousMarket` in `Defs.lean` and the theorem `continuous_dividends` do. Without this condition the bound can fail. Take K = 100, S = 105, Δ = 10 and k(t) = 90 + 10t on [0, 1]. Let U be uniform on (1/2, 1), let the information be trivial before time 1/2, and let U be known from time 1/2 on. Then F_t = 95 + 100·1{t = U} is a nonnegative martingale, and the largest European price is 5. Exercise at the stopping time U pays more than 95, while 5M is about 12.94.

To build: `lake exe cache get`, then `lake build`. To print the axioms: `lake build AmericanCallSharpCeilingBlackQuotes.Verify`.

## Limits

The constant is a least upper bound over all martingale models and all filtrations. If λ > 1, the worst ratio of every schedule is strictly below it. The formula 2 + ln λ holds in the range stated in the table, and it does not apply, for example, at S = 102, K = 100, Δ = 10. See `BARRIERS.md` for what is not formalized.

## Prior Work and Antecedents

Semi-static hedges of American options by European options and the stock, their linear programming dual and the role of extra information are known from the works of Neuberger, of Hobson and Neuberger, and of Aksamit, Deng, Obłój and Tan listed below. The waiting-time formulas for the queue are classical. The literature search found no earlier bound for the American price by a multiple of the largest European price, and no earlier link between this problem and a queue. That is the outcome of a search and does not prove that none exists.

- Fischer Black, *Fact and Fantasy in the Use of Options*. [doi:10.2469/faj.v31.n4.36](https://doi.org/10.2469/faj.v31.n4.36). Named as the origin of Black's approximation. The formal statements define the approximation themselves.
- Sven Karbach, *Sharp upper bounds for Bermudan puts from European option smiles*. [arXiv:2612.26498](https://arxiv.org/abs/2612.26498). Closest work found. The largest price of a Bermudan put when the marginal laws at the exercise dates are fixed. It states no bound by a multiple of the largest European price.
- David Hobson, Anthony Neuberger, *On the value of being American*. [arXiv:1604.02269](https://arxiv.org/abs/1604.02269), [doi:10.1007/s00780-016-0314-2](https://doi.org/10.1007/s00780-016-0314-2). Published as Model uncertainty and the pricing of American options, Finance and Stochastics 21 (2017), doi 10.1007/s00780-016-0314-2. Linear programming duality for the highest American price that is consistent with given European call prices. Read in part.
- Anthony Neuberger, *Bounds on the American option*. [PDF](https://warwick.ac.uk/fac/soc/wbs/subjects/finance/faculty1/anthony_neuberger/bounds.pdf). The highest feasible price equals the cost of the cheapest dominating portfolio, for given European prices. Read in part.
- Anna Aksamit, Shuoqing Deng, Jan Obłój, Xiaolu Tan, *Robust pricing–hedging duality for American options in discrete time financial markets*. [arXiv:1604.05517](https://arxiv.org/abs/1604.05517). General duality between prices and hedges for American options. Credited in the written proof together with the two works above.
- David Hobson, Dominykas Norgilas, *Model-independent upper bounds for the prices of Bermudan options with convex payoffs*. [arXiv:2503.13328](https://arxiv.org/abs/2503.13328). Two exercise dates with fixed marginal laws. Read in part.
- David Hobson, Anthony Neuberger, *More on hedging American options under model uncertainty*. [arXiv:1604.02274](https://arxiv.org/abs/1604.02274). Reconciles two results on the model-free upper bound for an American option, given European option prices. Only the abstract was read.
- Ivan Guo, Jan Obłój, *Robust Pricing and Hedging of American Options in Continuous Time*. [arXiv:2510.05463](https://arxiv.org/abs/2510.05463). Duality between prices and hedges in continuous time. Only the abstract was read.
- Timur Misirpashayev, *Constructive Model-Free Lower Bound for Bermudan Options*. [arXiv:2611.38922](https://arxiv.org/abs/2611.38922). A lower bound with fixed marginal laws, the opposite direction. Only the abstract was read.
- Mathias Beiglböck, Marcel Nutz, *Martingale Inequalities and Deterministic Counterparts*. [arXiv:1401.4698](https://arxiv.org/abs/1401.4698). A general method for optimal bounds in martingale inequalities. Only the abstract was read.
- Kevin W. Lu, *Discrete dividends after maturity adjust the stock and strike prices*. [arXiv:2607.24973](https://arxiv.org/abs/2607.24973). Black's approximation in the Black–Scholes model with one dividend before maturity. Read in part.
- Zixuan He, *What price histories and European quotes determine about Bermudan puts*. [doi:10.5281/zenodo.25363295](https://doi.org/10.5281/zenodo.25363295). Concerns fixed marginal laws. Only the abstract in the DataCite metadata was read, because the record is deleted.
- Yongqing Xu, *Robust bounds for American fixed-strike lookback puts*. [arXiv:2611.30980](https://arxiv.org/abs/2611.30980). A different payoff. Only the abstract was read.
- Henk Tijms, Koen Staats, *Negative probabilities at work in the M/D/1 queue*. [doi:10.1017/S0269964807070040](https://doi.org/10.1017/S0269964807070040). Approximations for the waiting time in the M/D/1 queue. Only the zbMATH summary was read.
- Lauri Viitasaari, *Option prices with call prices*. [arXiv:1207.6205](https://arxiv.org/abs/1207.6205). Bounds an American price with a fixed convex payoff by the European price of the same payoff plus two terms, one in the bond price and one in the drift of the discounted underlying. The second vanishes for a martingale. Read in part.
- Erhan Bayraktar, Yu-Jui Huang, Zhou Zhou, *On hedging American options under model uncertainty*. [arXiv:1309.2982](https://arxiv.org/abs/1309.2982). Sub- and superhedging prices of American options with static positions in European options. Only the abstract was read.
- David Hobson, Dominykas Norgilas, *Robust bounds for the American Put*. [arXiv:1711.06466](https://arxiv.org/abs/1711.06466). Two exercise dates with fixed marginal laws. Read in part.
- Tongseok Lim, *Optimal exercise decision of American options under model uncertainty*. [arXiv:2310.14473](https://arxiv.org/abs/2310.14473). Two exercise dates with fixed marginal laws. Only the abstract was read.
- J. S. H. van Leeuwaarden, A. H. Löpker, A. J. E. M. Janssen, *Connecting Renewal Age Processes with M/D/1 and M/D/∞ Queues Through Stick Breaking*. [doi:10.1080/15326340903517147](https://doi.org/10.1080/15326340903517147). States Erlang's formula for the waiting time in the M/D/1 queue. Section 3.7 of the 2008 preprint was read.
- Kwangil Bae, *Analytical Approximations of American Call Options with Discrete Dividends*. [doi:10.1108/jdqs-03-2018-b0001](https://doi.org/10.1108/jdqs-03-2018-b0001). Upper and lower bounds under piecewise geometric Brownian motion, one model. Only the abstract was read.
- Classical queueing theory: the Pollaczek–Khinchine formula, Erlang's formula for the M/D/1 queue, and exponential bounds of the type known from Cramér, Lundberg and Kingman. The package proves the facts it needs.

Related Lean developments:

- An earlier Lean package by the same author treats the same model with a fixed number of dividends. It is unpublished and has no public repository. The proofs of Farkas' lemma and finite duality in `Duality.lean` and of the hedge inequality in `Hedge.lean` were adapted from it. It is not a dependency, and every adapted proof is contained in full in this package.
- [mathfinlib, pull request 1037](https://github.com/formal-applied-math/mathfinlib/pull/1037). According to its description it proves that Black's approximation is a lower bound, for one dividend. No code is shared.

## License

Apache-2.0, see `LICENSE`.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
