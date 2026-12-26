# Search log

> This package omits the external script described here.

Claim: The sharp worst-case ratio of an American call to Black's approximation over any number of dividends
Pod: american-call-sharp-ceiling-from-black-quotes-synthesis; role: novelty.
Written with the external script (the literature-search skill).

## Restatements

Original objects: K > 0 strike, Δ < K total dividends, S > Δ spot, F nonnegative martingale from F_0 = S − Δ, strikes K_1 = K − Δ < … < K_{n+1} = K, E_i = E(F_i − K_i)^+, 𝔹 = max_i E_i, A = sup_τ E(F_τ − K_τ)^+. Claim: for S > K, sup A/𝔹 over all n, all schedules with total Δ and all markets is M = 1 + min_{0≤σ<1}[a(1−σ) + q_σ(p)], p = 1 − Δ/K, a = (K−Δ)/(S−K); for S ≤ K the supremum is infinite (n+1 for fixed n).

### Restatement A: optimal stopping and martingale inequalities (probability)

- Map: discounted ex-dividend price ↔ nonnegative martingale F with fixed mean F_0; strike less unpaid dividends ↔ deterministic nondecreasing boundary k on [0,T], from K − Δ to K; European price ↔ value of a deterministic (non-adapted) time t; Black's approximation ↔ best deterministic time; American price ↔ best stopping time, in any filtration to which F is a martingale.
- Statement: for every nonnegative martingale F with constant mean F_0 > K − Δ = k(0) (that is, S > K) and every stopping time τ, E(F_τ − k(τ))^+ ≤ M · sup_t E(F_t − k(t))^+, with M the least constant valid for all F. Quantifiers: K, F_0, Δ fixed; supremum over F, filtration and n (or over all continuous k with the same endpoints). Normalization: no discounting.
- Equivalent dual form: the cheapest semi-static superhedge of the American claim by cash, the stock and one European call per exercise date, with total cost bounded by M times the largest call price (model-independent American option bound; martingale optimal transport with stopping).
- Broader theorems that could specialize: robust pricing–hedging duality for American options with finitely many static calls; "adaptive versus deterministic stopping" (adaptivity gap, prophet-type) inequalities; maximal inequalities for martingales with given potential functions.

### Restatement B: queueing and ruin theory (applied probability)

- Map: K_i/K ↔ tail level x of the stationary waiting time; hedge weight on the i-th call ↔ quantile increment q_σ(K_i/K) − q_σ(K_{i+1}/K); σ ↔ load (arrival rate 1, deterministic service σ); M − 1 ↔ minimum over the load of a linear idle cost a(1 − σ) plus the p-tail quantile of W_σ.
- Statement: M − 1 = min over 0 ≤ σ < 1 of a(1 − σ) + q_σ(p), where P(W_σ > t) is the M/D/1 waiting-time tail (Pollaczek–Khinchine; Erlang's formula). The same tail is the infinite-time ruin probability of the Cramér–Lundberg process with deterministic claims of size σ, and 1 − tail solves the delay equation g'(t) = g(t) − g(t − σ).
- Quantifiers: a > 0 and p in (0,1) fixed; minimum over σ only.
- Search lead (uncertain translation): a capacity or premium choice that minimizes linear cost plus a waiting-time (or ruin) quantile for deterministic service would share the formula for M, but would not by itself contain the martingale inequality.

### Outcomes by restatement

- Restatement A: searched on Google Scholar (keyed; "optimal stopping martingale nonnegative American option model-independent upper bound ratio European prices sharp constant" and "adaptive versus deterministic stopping times martingale ratio sharp constant expected reward"), CORE (keyed; American option upper bound given European option prices), arXiv, Hexagon, zbMATH, OpenAlex and web search. Outcome: a model-free literature that fixes the European prices or marginal laws and solves for the largest American price (Neuberger 2007; Hobson and Neuberger 2017; Hobson and Norgilas; Karbach 2026). No hit states a multiple of the largest European price.
- Restatement B: searched on CORE (keyed; "M/D/1 queue stationary waiting time quantile minimum over load deterministic service ruin probability"), Google Scholar (keyed; "capacity choice waiting time quantile M/D/1 minimize load cost plus percentile deterministic service explicit"), zbMATH, arXiv, OEIS and web search. Outcome: work on the M/D/1 waiting time itself. No hit minimizes a linear cost plus its quantile over the load, and none links it to a stopping problem.
- Specialization check, Karbach Theorem 4.5 (nearest broader theorem). Mapping: Y = -F, strikes -K_i, common mean, any integrable marginals, enlarged filtrations: all hypotheses of the present setting are met, so for each fixed set of marginal laws his formula gives sup A. The present claim takes a further supremum over all marginal laws with E_i <= B, with the forward fixed, and then over n and all schedules with total Delta. His recursion of shadows would have to be optimized over all chains of laws. No result stated or quoted there does this, and we found no short argument that yields the minimum of quantiles. Relation: relative.

## Budget

## Searches

| time_utc | engine | pod | role | query | total | returned | out |
|---|---|---|---|---|---|---|---|
| 2026-12-25T08:23:34Z | arxiv |  |  | abs:"American option" AND abs:"model-independent" AND abs:bounds | 0 | 0 | records/20261225T082334Z-arxiv-abs-american-option-and-abs-model-indepe.json |
| 2026-12-25T08:23:36Z | arxiv |  |  | all:"Black's approximation" AND all:"American call" AND all:dividends | 0 | 0 | records/20261225T082336Z-arxiv-all-black-s-approximation-and-all-americ.json |
| 2026-12-25T08:23:43Z | arxiv |  |  | abs:"American options" AND abs:"robust" AND abs:"superhedging" AND abs:"European" | 0 | 0 | records/20261225T082343Z-arxiv-abs-american-options-and-abs-robust-and.json |
| 2026-12-25T08:23:48Z | arxiv |  |  | abs:"optimal stopping" AND abs:"deterministic times" AND abs:ratio AND abs:martingale | 0 | 0 | records/20261225T082348Z-arxiv-abs-optimal-stopping-and-abs-determinist.json |
| 2026-12-25T08:23:55Z | arxiv |  |  | abs:"American call" AND abs:"discrete dividends" AND abs:bound | 0 | 0 | records/20261225T082355Z-arxiv-abs-american-call-and-abs-discrete-divid.json |
| 2026-12-25T08:24:00Z | hexagon |  |  | American call option Black approximation discrete dividends sharp bound | 0 | 0 | records/20261225T082400Z-hexagon-american-call-option-black-approximation.json |
| 2026-12-25T08:24:17Z | hexagon |  |  | model-independent bounds American options semi-static hedging European calls | 0 | 0 | records/20261225T082417Z-hexagon-model-independent-bounds-american-option.json |
| 2026-12-25T08:24:38Z | hexagon |  |  | optimal stopping versus deterministic time martingale sharp constant | 0 | 0 | records/20261225T082438Z-hexagon-optimal-stopping-versus-deterministic-ti.json |
| 2026-12-25T08:24:48Z | hexagon |  |  | M/D/1 waiting time quantile American option | 0 | 0 | records/20261225T082448Z-hexagon-m-d-1-waiting-time-quantile-american-opt.json |
| 2026-12-25T08:24:58Z | datacite |  |  | Black AND (American AND call AND dividends AND approximation) | 2 | 2 | records/20261225T082458Z-datacite-black-and-american-and-call-and-dividend.json |
| 2026-12-25T08:25:07Z | datacite |  |  | Hobson AND (American OR "model-independent") | 1560 | 6 | records/20261225T082507Z-datacite-hobson-and-american-or-model-independent.json |
| 2026-12-25T08:25:43Z | datacite |  |  | Neuberger AND (American OR bounds) | 86 | 10 | records/20261225T082543Z-datacite-neuberger-and-american-or-bounds.json |
| 2026-12-25T08:26:24Z | oeis |  |  | M/D/1 queue waiting time | 0 | 0 | records/20261225T082624Z-oeis-m-d-1-queue-waiting-time.json |
| 2026-12-25T08:26:34Z | oeis |  |  | 2,5,8,7,7,8,6,6,4 | 0 | 0 | records/20261225T082634Z-oeis-2-5-8-7-7-8-6-6-4.json |
| 2026-12-25T08:26:44Z | oeis |  |  | optimal stopping martingale constant | 0 | 0 | records/20261225T082644Z-oeis-optimal-stopping-martingale-constant.json |
| 2026-12-25T08:27:05Z | zbmath |  |  | American option model-independent bounds European calls |  | 0 | error: HTTP 404: {'result': None, 'status': {'execution': 'Entry not found!...', 'execution_bool': False, 'internal_code': 'successful access. No results found.', 'last_id': None, 'nr_total_results': None, 'nr_request |
| 2026-12-25T08:27:14Z | zbmath |  |  | American call discrete dividends bound Black approximation |  | 0 | error: HTTP 404: {'result': None, 'status': {'execution': 'Entry not found!...', 'execution_bool': False, 'internal_code': 'successful access. No results found.', 'last_id': None, 'nr_total_results': None, 'nr_request |
| 2026-12-25T08:27:25Z | zbmath |  |  | optimal stopping sharp inequality deterministic times submartingale ratio |  | 0 | error: HTTP 404: {'result': None, 'status': {'execution': 'Entry not found!...', 'execution_bool': False, 'internal_code': 'successful access. No results found.', 'last_id': None, 'nr_total_results': None, 'nr_request |
| 2026-12-25T08:27:32Z | zbmath |  |  | M/D/1 waiting time quantile optimal |  | 0 | error: HTTP 404: {'result': None, 'status': {'execution': 'Entry not found!...', 'execution_bool': False, 'internal_code': 'successful access. No results found.', 'last_id': None, 'nr_total_results': None, 'nr_request |
| 2026-12-25T08:27:42Z | scholar | american-call-sharp-ceiling-from-black-quotes-synthesis | novelty | optimal stopping martingale nonnegative "American option" model-independent upper bound ratio European prices sharp constant |  | 10 | records/20261225T082742Z-scholar-optimal-stopping-martingale-nonnegative.json |
| 2026-12-25T08:27:43Z | core | american-call-sharp-ceiling-from-black-quotes-synthesis | novelty | M/D/1 queue stationary waiting time quantile minimum over load deterministic service ruin probability | 163058543 | 10 | records/20261225T082743Z-core-m-d-1-queue-stationary-waiting-time-quan.json |
| 2026-12-25T08:27:54Z | scholar | american-call-sharp-ceiling-from-black-quotes-synthesis | novelty | "Black's approximation" American call discrete dividends upper bound error worst case |  | 3 | records/20261225T082754Z-scholar-black-s-approximation-american-call-disc.json |
| 2026-12-25T08:28:13Z | hexagon |  |  | American option bounds |  | 0 | error: hexagonmath.org stopped until 2026-12-25T08:28:46Z: HTTP 429, Retry-After: 60; nothing sent |
| 2026-12-25T08:28:13Z | arxiv |  |  | all:American AND all:option AND all:robust AND all:bounds | 5 | 5 | records/20261225T082813Z-arxiv-all-american-and-all-option-and-all-robu.json |
| 2026-12-25T08:28:13Z | scholar | american-call-sharp-ceiling-from-black-quotes-synthesis | novelty | Sharp upper bounds for Bermudan puts from European option smiles |  | 1 | records/20261225T082812Z-scholar-sharp-upper-bounds-for-bermudan-puts-fro.json |
| 2026-12-25T08:28:13Z | openalex |  |  | American option upper bound European option prices model-free | 88796 | 15 | records/20261225T082813Z-openalex-american-option-upper-bound-european-opt.json |
| 2026-12-25T08:28:14Z | hexagon |  |  | robust American options hedging |  | 0 | error: hexagonmath.org stopped until 2026-12-25T08:28:46Z: HTTP 429, Retry-After: 60; nothing sent |
| 2026-12-25T08:28:13Z | zbmath |  |  | American option | 2406 | 20 | records/20261225T082813Z-zbmath-american-option.json |
| 2026-12-25T08:28:14Z | scholar | american-call-sharp-ceiling-from-black-quotes-synthesis | novelty | American option price at most constant times European option price Bermudan ratio sharp "European" maximum over maturities |  | 10 | records/20261225T082814Z-scholar-american-option-price-at-most-constant-t.json |
| 2026-12-25T08:28:16Z | hexagon |  |  | optimal stopping sharp constant |  | 0 | error: hexagonmath.org stopped until 2026-12-25T08:28:46Z: HTTP 429, Retry-After: 60; nothing sent |
| 2026-12-25T08:28:17Z | scholar | american-call-sharp-ceiling-from-black-quotes-synthesis | novelty | adaptive versus deterministic stopping times martingale ratio sharp constant expected reward |  | 10 | records/20261225T082817Z-scholar-adaptive-versus-deterministic-stopping-t.json |
| 2026-12-25T08:28:16Z | openalex |  |  | American call known dividends upper bound Black approximation | 2954 | 15 | records/20261225T082816Z-openalex-american-call-known-dividends-upper-boun.json |
| 2026-12-25T08:28:15Z | arxiv |  |  | ti:"American options" AND abs:"model uncertainty" | 5 | 5 | records/20261225T082815Z-arxiv-ti-american-options-and-abs-model-uncert.json |
| 2026-12-25T08:28:21Z | openalex |  |  | On the value of being American | 9319526 | 15 | records/20261225T082821Z-openalex-on-the-value-of-being-american.json |
| 2026-12-25T08:28:17Z | zbmath |  |  | American options robust hedging | 55 | 20 | records/20261225T082817Z-zbmath-american-options-robust-hedging.json |
| 2026-12-25T08:28:21Z | arxiv |  |  | all:"Bermudan" AND all:"European option" AND all:bounds | 2 | 2 | records/20261225T082821Z-arxiv-all-bermudan-and-all-european-option-and.json |
| 2026-12-25T08:28:27Z | openalex |  |  | Bermudan option European smiles sharp upper bound | 145 | 15 | records/20261225T082827Z-openalex-bermudan-option-european-smiles-sharp-up.json |
| 2026-12-25T08:28:27Z | arxiv |  |  | all:"optimal stopping" AND all:martingale AND all:"sharp constant" | 0 | 0 | records/20261225T082827Z-arxiv-all-optimal-stopping-and-all-martingale.json |
| 2026-12-25T08:28:27Z | zbmath |  |  | waiting time M/D/1 | 312 | 20 | records/20261225T082827Z-zbmath-waiting-time-m-d-1.json |
| 2026-12-25T08:28:35Z | zbmath |  |  | optimal stopping martingale inequality | 76 | 20 | records/20261225T082835Z-zbmath-optimal-stopping-martingale-inequality.json |
| 2026-12-25T08:28:12Z | s2 |  |  | American option model-independent upper bound European prices |  | 0 | error: HTTP 429: Too Many Requests. Please wait and try again or apply for a key for higher rate limits. https://www.semanticscholar.org/product/api#api-key-form; api.semanticscholar.org stopped until 2026-12-25T08:31:27Z |
| 2026-12-25T08:30:36Z | s2 |  |  | Bermudan American option to European option ratio bound | 6 | 6 | records/20261225T083036Z-s2-bermudan-american-option-to-european-opt.json |
| 2026-12-25T08:34:45Z | arxiv |  |  | abs:"American call" AND abs:dividends | 6 | 6 | records/20261225T083445Z-arxiv-abs-american-call-and-abs-dividends.json |
| 2026-12-25T08:34:45Z | scholar | american-call-sharp-ceiling-from-black-quotes-synthesis | novelty | American call option cash dividends ratio to largest European call model-free sharp bound number of dividends |  | 10 | records/20261225T083445Z-scholar-american-call-option-cash-dividends-rati.json |
| 2026-12-25T08:34:47Z | scholar | american-call-sharp-ceiling-from-black-quotes-synthesis | novelty | capacity choice waiting time quantile M/D/1 minimize load cost plus percentile deterministic service explicit |  | 10 | records/20261225T083447Z-scholar-capacity-choice-waiting-time-quantile-m.json |
| 2026-12-25T08:34:46Z | arxiv |  |  | abs:"optimal stopping" AND abs:"European" AND abs:"American" AND abs:ratio | 0 | 0 | records/20261225T083446Z-arxiv-abs-optimal-stopping-and-abs-european-an.json |
| 2026-12-25T08:34:50Z | core | american-call-sharp-ceiling-from-black-quotes-synthesis | novelty | American option upper bound given European option prices martingale optimal stopping sharp | 32616600 | 10 | records/20261225T083449Z-core-american-option-upper-bound-given-europe.json |
| 2026-12-25T08:34:53Z | arxiv |  |  | abs:"early exercise" AND abs:"model-free" | 0 | 0 | records/20261225T083453Z-arxiv-abs-early-exercise-and-abs-model-free.json |
| 2026-12-25T08:34:45Z | hexagon |  |  | American option | 1 | 1 | records/20261225T083445Z-hexagon-american-option.json |
| 2026-12-25T08:34:59Z | arxiv |  |  | abs:"M/D/1" AND abs:"waiting time" | 3 | 3 | records/20261225T083459Z-arxiv-abs-m-d-1-and-abs-waiting-time.json |
| 2026-12-25T08:34:45Z | datacite |  |  | Karbach AND (Bermudan OR American) | 7 | 7 | records/20261225T083445Z-datacite-karbach-and-bermudan-or-american.json |
| 2026-12-25T08:35:04Z | hexagon |  |  | optimal stopping martingale | 4 | 4 | records/20261225T083504Z-hexagon-optimal-stopping-martingale.json |
| 2026-12-25T08:35:13Z | datacite |  |  | Dividends AND ("American call" OR "Black approximation") | 3 | 3 | records/20261225T083513Z-datacite-dividends-and-american-call-or-black-app.json |
| 2026-12-25T08:35:35Z | hexagon |  |  | Black approximation dividends | 0 | 0 | records/20261225T083535Z-hexagon-black-approximation-dividends.json |
| 2026-12-25T08:35:37Z | datacite |  |  | Norgilas AND (Bermudan OR American) | 5 | 5 | records/20261225T083537Z-datacite-norgilas-and-bermudan-or-american.json |
| 2026-12-25T08:35:55Z | hexagon |  |  | model-independent bounds | 4 | 4 | records/20261225T083555Z-hexagon-model-independent-bounds.json |
| 2026-12-25T08:36:36Z | scholar | american-call-sharp-ceiling-from-black-quotes-synthesis | novelty | "What price histories and European quotes determine about Bermudan puts" |  | 0 | records/20261225T083636Z-scholar-what-price-histories-and-european-quotes.json |
| 2026-12-25T08:37:11Z | se/math |  |  | American call dividends Black approximation upper bound European | 0 | 0 | records/20261225T083711Z-se/math-american-call-dividends-black-approximat.json |
| 2026-12-25T08:37:11Z | arxiv |  |  | ti:"Martingale inequalities and deterministic counterparts" | 1 | 1 | records/20261225T083711Z-arxiv-ti-martingale-inequalities-and-determini.json |
| 2026-12-25T08:37:11Z | zbmath |  |  | American call dividends | 49 | 20 | records/20261225T083711Z-zbmath-american-call-dividends.json |
| 2026-12-25T08:37:24Z | arxiv |  |  | ti:"Constructive model-free lower bound for Bermudan options" | 1 | 1 | records/20261225T083724Z-arxiv-ti-constructive-model-free-lower-bound-f.json |
| 2026-12-25T08:37:29Z | zbmath |  |  | Bermudan option bounds | 32 | 20 | records/20261225T083729Z-zbmath-bermudan-option-bounds.json |
| 2026-12-25T08:37:36Z | arxiv |  |  | ti:"Robust Pricing and Hedging of American Options in Continuous Time" | 1 | 1 | records/20261225T083736Z-arxiv-ti-robust-pricing-and-hedging-of-america.json |

## Candidates

| id | engine | source | title | relation | passage |
|---|---|---|---|---|---|
| C1 | arxiv | arXiv:2612.26498 | Sharp upper bounds for Bermudan puts from European option smiles | relative | Read in full (v1). Abstract: 'We determine the largest price of a Bermudan put consistent with the European option smiles at its n exercise dates.' Sec. 2.2 (p. 3): 'the same framework accommodates deterministic cash dividends' and 'the corresponding results for Bermudan calls follow immediately by reflection'. Theorem 4.5 gives the value for FIXED marginals; it states no bound by a multiple of the largest European price, no supremum over marginals or number of dates, and no queueing quantile. |
| C2 | scholar | doi:10.1007/s00780-016-0314-2 | Model uncertainty and the pricing of American options | relative | Accepted version, parts read (abstract, Sec. 1-2 in part, theorem statements). Abstract: 'identifying the supremum on the price of an American option when we do not impose a model, but rather consider the class of all models which are consistent with a family of European call prices.' Theorem 2.20 is a linear-programming duality for given call prices; no ratio to the largest European price. |
| C3 | websearch | https://warwick.ac.uk/fac/soc/wbs/subjects/finance/faculty1/anthony_neuberger/bounds.pdf | Bounds on the American Option (Neuberger, 2007) | relative | Parts read (Sec. 1-2 and Table I). Theorem 2.2: 'The cost of the cheapest dominating portfolio c(E*) is equal to the maximum feasible price v(F*)'. Sec. 2.5: the extension 'to known cash dividends is straightforward'. Bound is a linear program for given European prices; no uniform constant. |
| C4 | arxiv | arXiv:2503.13328 | Model-independent upper bounds for the prices of Bermudan options with convex payoffs | relative | Introduction and theorem list read. Abstract: 'finding the robust, or model-free, no-arbitrage bound on the price of a Bermudan option with two possible exercise dates, given the prices of co-maturing European options.' Two dates, fixed marginals; no ratio bound. |
| C5 | arxiv | arXiv:1604.02274 | More on hedging American options under model uncertainty | relative | Abstract: 'reconcile two different results concerning the model-free upper bound on the price of an American option, given a set of European option prices.' Duality and filtration question, not a ratio. |
| C6 | arxiv | arXiv:2510.05463 | Robust Pricing and Hedging of American Options in Continuous Time | relative | Abstract: 'We prove the robust pricing-hedging duality.' Continuous-time duality for given European prices under volatility constraints; no explicit constant. |
| C7 | arxiv | arXiv:2611.38922 | Constructive Model-Free Lower Bound for Bermudan Options | relative | Abstract: 'The one-dimensional marginal distributions of the underlying are fixed at every exercise date, while the joint law is allowed to range over all martingale couplings.' Lower bound, the opposite direction. |
| C8 | arxiv | arXiv:1401.4698 | Martingale Inequalities and Deterministic Counterparts | relative | Abstract: 'the optimal bound in the martingale inequality is determined by a fixed point of a simple nonlinear operator involving a concave envelope.' A general method; abstract states no inequality between the best stopping time and the best deterministic time. |
| C9 | arxiv | arXiv:2607.24973 | Discrete dividends after maturity adjust the stock and strike prices | relative | Abstract: 'derive an extension of the Roll-Geske-Whaley formula when there are dividends after maturity'. Same contract and Black's approximation, inside the Black-Scholes escrowed model with a single dividend before maturity; no worst-case ratio. |
| C10 | websearch | https://github.com/formal-applied-math/mathfinlib/pull/1037 | mathfinlib PR 1037 (American call with one cash dividend) | relative | PR text: 'American call with one cash dividend: the ex-date threshold and Black's approximation as a proved lower bound'. The lower direction, one dividend; no upper multiple. |
| C11 | datacite | doi:10.5281/zenodo.25363295 | What price histories and European quotes determine about Bermudan puts | relative | Record abstract only (Zenodo API answered HTTP 410, record deleted): 'Karbach, §8, first question asks for the largest calibrated value when the holder sees only prices.' Fixed marginals; no ratio to European prices in the abstract. |
| C12 | arxiv | arXiv:2611.30980 | Robust bounds for American fixed-strike lookback puts | irrelevant | Abstract: 'we study the maximal expected discounted payoff of an American fixed-strike lookback put'. A different payoff. |
| C13 | zbmath | Zbl 1110.60088 | Negative probabilities at work in the M/D/1 queue | irrelevant | Summary: 'approximations to the state probabilities and waiting-time probabilities in the M/D/1 queue'. Shares the waiting-time law only; no minimum over the load and no martingale bound. |

## Unavailable

## Web searches (assistant search tool; times not recorded)

- Sharp upper bound of the American call as a multiple of Black's approximation: no ratio result; background on Black's approximation.
- American price bounded by a constant times the supremum of European prices (arXiv): Neuberger, Hobson-Neuberger, Hobson-Norgilas.
- American call, cash dividends, worst-case ratio, n+1 (arXiv, extended mode): arXiv:2607.24973 and mathfinlib PR 1037.
- Ratio of the optimal stopping value to the best deterministic time; moving-barrier martingale inequality (two searches): Dubins-Schwarz and Burkholder-Davis-Gundy type results, from snippets only; none with this inequality.
- Black's approximation with M/D/1, waiting time or Pollaczek (arXiv); minimum over the load of a linear cost plus an M/D/1 quantile: no link found.
- Exact title of arXiv:2612.26498 and the mathfinlib formalization (two searches): no further relevant hits.

## Not searched

- Print and paywalled option-pricing monographs and textbooks (for example chapters on Black's approximation and the Roll-Geske-Whaley formula) were not opened; only indexed metadata and snippets were seen.
- Unindexed seminar notes, theses and trading-desk notes were not searched.
- Hexagon: three queries met HTTP 429 (Retry-After 60) and one later query ran out of time; other Hexagon queries completed. Long word queries there returned 0 and are weak evidence.
- Semantic Scholar: one query failed with HTTP 429. zbMATH: four long queries returned no records and were logged as HTTP 404; shorter queries completed.
- Zenodo record 25363295 (He) is deleted (HTTP 410), so only its DataCite abstract was seen. It concerns fixed marginals.
- "Optimal stopping and American options with discrete dividends and exogenous risk" (Zbl 1079.91020) was seen as a title only; zbMATH withholds the review. It was not read.
- Only arXiv:2612.26498 was read in full. Hobson-Neuberger, Neuberger and Hobson-Norgilas were read in part, and the other candidates from abstracts.
