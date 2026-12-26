"""Evaluate the constant and the finite-schedule ratios printed in the paper.

Money is measured in units of the strike.  Standard library only.
"""
# Standard Library
from decimal import Decimal as Dec
from decimal import getcontext
from fractions import Fraction

# First Party
from ouropen_emit import Emitter

getcontext().prec = 60


def tail(sigma, t):
    """P(W_sigma > t) for t >= 0 by Erlang's formula."""
    total, k, fact = Dec(0), 0, 1
    while k * sigma <= t:
        u = t - k * sigma
        power = u**k if k else Dec(1)
        total += (-1)**k * power * u.exp() / fact
        k += 1
        fact *= k
    return 1 - (1 - sigma) * total


def quantile(sigma, x):
    """The least t >= 0 with P(W_sigma > t) <= x."""
    if x >= sigma:
        return Dec(0)
    low, high = Dec(0), Dec(1)
    while tail(sigma, high) > x:
        high *= 2
    for _ in range(150):
        mid = (low + high) / 2
        low, high = (mid, high) if tail(sigma, mid) > x else (low, mid)
    return high


def bracket(a, p, sigma):
    return a * (1 - sigma) + quantile(sigma, p)


def constant(a, p, step=Dec('1e-7')):
    """Lower and upper bounds for M from convexity of the bracket."""
    low, high = Dec(0), 1 - Dec('1e-6')
    for _ in range(90):
        left = low + (high - low) / 3
        right = high - (high - low) / 3
        if bracket(a, p, left) <= bracket(a, p, right):
            high = right
        else:
            low = left
    mid = (low + high) / 2
    f0 = bracket(a, p, mid)
    f1 = bracket(a, p, mid - step)
    f2 = bracket(a, p, mid + step)
    assert f1 > f0 and f2 > f0
    return 1 + f0 - max(f1 - f0, f2 - f0), 1 + f0, mid


def least_weight(strikes, s):
    """Least total of the call weights satisfying (H) for a given s."""
    n = len(strikes) - 1
    sums = [0] * (n + 1)
    for i in range(n - 1, -1, -1):
        best, part = sums[i + 1], 0
        for j in range(i + 1, n + 1):
            part += (strikes[j] - strikes[j - 1]) * sums[j]
            best = max(best, ((1 - s) * strikes[j] - strikes[i] + part)
                       / (strikes[j] - strikes[i]))
        sums[i] = best
    return sums[0]


def fixed_ratio(a, p, n):
    """R(D) for n equal dividends, by ternary search in s."""
    strikes = [p + (1 - p) * i / n for i in range(n + 1)]
    low, high = 0.0, 1.0
    for _ in range(70):
        left, right = low + (high - low) / 3, high - (high - low) / 3
        if a * left + least_weight(strikes, left) <= \
                a * right + least_weight(strikes, right):
            high = right
        else:
            low = left
    return 1 + a * low + least_weight(strikes, low)


def two_dividends(out):
    """Exact optimum for dividends (5, 5) at stock 105."""
    k = [Fraction(9, 10), Fraction(19, 20), Fraction(1)]
    s, w = Fraction(1, 20), (Fraction(1, 2), Fraction(0))
    pairs = [(i, j) for i in range(3) for j in range(i + 1, 3)]
    out.check('hedge_feasible', all(
        s * k[j] + sum((k[j] - k[m]) * w[m] for m in range(i, j))
        >= k[j] - k[i] for i, j in pairs))
    cost = 18 * s + sum(w)
    x = {(0, 2): 10, (1, 2): 8}
    out.check('multipliers_feasible',
              sum(k[j] * v for (_, j), v in x.items()) <= 18 and all(
                  sum((k[j] - k[m]) * v for (i, j), v in x.items()
                      if i <= m < j) <= 1 for m in range(2)))
    value = sum((k[j] - k[i]) * v for (i, j), v in x.items())
    out.check('two_dividend_optimum', cost == value == Fraction(7, 5))


def worst_market(out, eps=Fraction(1, 1000)):
    """Build the market of the lower bound for (5, 5) exactly."""
    k = [Fraction(9, 10), Fraction(19, 20), Fraction(1)]
    b, start = Fraction(1, 20), Fraction(19, 20)
    flat = [1 / v for v in k]
    types = []
    for (i, j), v in {(0, 2): 10, (1, 2): 8}.items():
        ladder = [1 / k[j] if i <= m <= j else flat[m] for m in range(3)]
        types.append((k[j] * v * b / start, ladder, i))
    types.append((b / start, flat[:2] + [Fraction(0)], 2))
    rest = 1 - sum(q for q, _, _ in types)
    if rest:
        types.append((rest, flat, 2))
    means = [sum(q * z[m] for q, z, _ in types) for m in range(3)]
    r = next(m for m in range(3) if means[m] <= 1 / start)
    if r:
        mix = (1 / start - means[r]) / (means[r - 1] - means[r])
        types = [(q, [mix * z[r - 1] + (1 - mix) * z[r]] * r + z[r:], i)
                 for q, z, i in types]
    low = [k[0] / (v * start) for v in k]
    types = [(q, [(1 - eps) * u + eps * v for u, v in zip(z, low)], i)
             for q, z, i in types]
    out.check('market_is_martingale', rest >= 0
              and sum(q for q, _, _ in types) == 1
              and start * sum(q * z[0] for q, z, _ in types) <= 1
              and all(z[0] >= z[1] >= z[2] > 0 for _, z, _ in types)
              and all(z[m] <= flat[m] for _, z, _ in types for m in range(3)))
    quotes = [start * sum(q * (1 - k[m] * z[m]) for q, z, _ in types)
              for m in range(3)]
    value = start * sum(q * (1 - k[i] * z[i]) for q, z, i in types)
    out.check('market_quotes', max(quotes) == quotes[2] == b)
    out.check('market_ratio', value / b >= (1 - eps) * Fraction(12, 5))


def main():
    out = Emitter()
    worst_market(out)
    p = Dec('0.9')
    two_dividends(out)
    rows = {n: [] for n in (1, 2, 4, 10, 40)}
    for stock in (105, 102):
        a = Dec(90) / (stock - 100)
        low, high, sigma = constant(a, p)
        out.check(f'bounds_{stock}', high - low < Dec('1e-7'))
        value = f'{high:.6f}'
        out.check(f'rounding_{stock}',
                  abs(low - Dec(value)) < Dec('5e-7')
                  and abs(high - Dec(value)) < Dec('5e-7'))
        out.emit(f'M{stock}', value, note='Constant M, six decimals')
        out.emit(f'sigma{stock}', f'{sigma:.4f}', note='Minimising load')
        for n, cells in rows.items():
            ratio = fixed_ratio(float(a), 0.9, n)
            gap = 10 / (n * (stock - 100))
            out.check(f'rate_{stock}_{n}',
                      float(high) - gap <= ratio < float(high))
            cells.append(f'{ratio:.3f}')
    out.check('log_value',
              abs(2 + Dec('1.8').ln() - Dec(out.values['M105']['raw']))
              < Dec('5e-7'))
    weight = quantile(1 - 1 / Dec(18), p)
    out.check('hedge_example', quantile(1 - 1 / Dec(18), Dec('0.95')) == 0
              and abs(weight - Dec('1.8').ln()) < Dec('1e-40'))
    out.emit('hedgeweight', f'{weight:.3f}', note='Calls of the first date')
    out.check('two_dividend_value', rows[2][0] == '2.400')
    for n, cells in rows.items():
        out.emit(f'R{n}a', cells[0], note=f'{n} equal dividends, stock 105')
        out.emit(f'R{n}b', cells[1], note=f'{n} equal dividends, stock 102')
    out.save()


if __name__ == '__main__':
    main()
