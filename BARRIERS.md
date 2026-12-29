# Formalization status

**Compared theorems still open: 0 of 16. External hypotheses: 0.**

All 16 compared theorems are proved in the library without `sorry` and without `native_decide`. The axioms used are among `propext`, `Classical.choice` and `Quot.sound`. The `sorry` placeholders in `Challenge.lean` are the statements for the comparison.

| Compared theorem | Status | Module |
|---|---|---|
| `waitingLaw_unique_stationary` | proved | `Queue.lean` |
| `waitTail_eq` | proved | `Erlang.lean` |
| `waitQuantile_isLeast` | proved | `Waiting.lean` |
| `sharpConst_isLeast` | proved | `Constant.lean` |
| `american_isLUB` | proved | `Continuous.lean` |
| `worstRatio_of_le_strike` | proved | `LowStock.lean` |
| `american_le_sharpConst_mul_black` | proved | `Worst.lean` |
| `worstRatio_tendsto_sharpConst` | proved | `Worst.lean` |
| `worstRatio_dichotomy` | proved | `Worst.lean` |
| `sharpConst_eq_two_add_log` | proved | `Constant.lean` |
| `sharpConst_bracket` | proved | `Bracket.lean` |
| `sharpConst_asymptotic` | proved | `Bracket.lean` |
| `american_le_hedge` | proved | `Hedge.lean` |
| `continuous_dividends` | proved | `Continuous.lean` |
| `numerical_values` | proved | `Numerics.lean` |
| `uniform_black_constant` | proved | `Main.lean` |

## Results the proof needs that Mathlib does not state in this form

- Duality for a finite linear program. `Duality.lean` proves Farkas' lemma for finitely many linear functionals and derives the form of duality that is used.
- The stationary waiting time of the M/D/1 queue and Erlang's formula. `Queue.lean` and `Erlang.lean` prove them. The written proof quotes the first one.
- Helly's selection theorem, which the written proof uses for many small dividends. The Lean proof avoids it by a direct estimate in `Limit.lean`.

## Not formalized

- The continuity of the quantile in the service time and the level together, and the convexity of the function that is minimised. The written proof uses them, and the Lean proof does not need them.
- The step from a traded stock with cash dividends to the martingale of prices net of unpaid dividends. The theorems start from the martingale.
- The queue as a process in time. The Lean statement is about one step, from the waiting time of a customer to that of the next one, and its stationary law.
- Dividends that are not known in advance, nonzero interest rates, a total dividend of at least the strike, and exercise between the listed dates in the model with finitely many dates. They are outside the statement.
- The trades in the stock after exercise that turn the position behind `american_le_hedge` into a semi-static hedge on every path. The theorem is an inequality between prices. The closing remark of `sources/proof.md` describes the trades, and no claim uses them.
- The separate numerical program mentioned in Section 7 of the written proof. It is not used in any proof.
- The comparison with earlier work. It is in `sources/litsearch.md` and is not a formal statement.
