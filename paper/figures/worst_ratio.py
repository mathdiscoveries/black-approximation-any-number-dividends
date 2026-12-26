"""Draw the worst-case ratio against the stock price.

Writes worst-ratio.png beside this file. Uses fixed_ratio of ../compute.py.
"""
from math import exp, factorial
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(HERE.parent))

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

from compute import fixed_ratio


def quantile(v, x):
    if x >= v:
        return 0.0

    def tail(t):
        return 1 - (1 - v) * sum((-1)**k * (t - k * v)**k * exp(t - k * v)
                                 / factorial(k) for k in range(int(t / v) + 1))
    lo, hi = 0.0, 8.0
    for _ in range(50):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if tail(mid) > x else (lo, mid)
    return hi


def constant(a):
    lo, hi = 0.0, 0.9999

    def f(v):
        return a * (1 - v) + quantile(v, 0.9)
    for _ in range(60):
        u, w = lo + (hi - lo) / 3, hi - (hi - lo) / 3
        lo, hi = (lo, w) if f(u) <= f(w) else (u, hi)
    return 1 + f(lo)


assert abs(constant(18) - 2.587787) < 1e-6
assert abs(constant(45) - 3.678244) < 1e-6

plt.rcParams.update({'font.family': 'Helvetica', 'font.size': 9})
INK, MUTED, GRID = '#191919', '#666666', '#e7e7e7'
SERIES = {1: '#86b6f0', 2: '#5598e7', 4: '#256abf', 16: '#104281'}
stocks = 100 + np.geomspace(1, 14, 140)
fig, ax = plt.subplots(figsize=(8.0, 2.45), dpi=300)
for n, color in SERIES.items():
    y = [fixed_ratio(90 / (s - 100), 0.9, n) for s in stocks]
    ax.plot(stocks, y, color=color, lw=1.8, solid_capstyle='round')
    ax.annotate(f'n = {n}', (stocks[0], y[0]), xytext=(-5, 0),
                textcoords='offset points', ha='right', va='center',
                color=INK)
bound = [constant(90 / (s - 100)) for s in stocks]
ax.plot(stocks, bound, color='#f47230', lw=2.4)
ax.annotate('M, any n', (stocks[0], bound[0]), xytext=(-5, 3),
            textcoords='offset points', ha='right', va='center',
            color=INK, weight='bold')
at = 2 + np.log(1.8)
ax.plot([105], [at], 'o', ms=7, mfc='#f47230', mec='white', mew=1.5)
ax.annotate('S = 105:\nM = 2 + ln 1.8 ≈ 2.59', (105, at), xytext=(4, 12),
            textcoords='offset points', color=INK,
            bbox={'fc': 'white', 'ec': 'none', 'pad': 1.5})
ax.axvline(109, color=MUTED, lw=0.8, ls=(0, (3, 3)))
ax.annotate('from S = 109 every schedule\nhas the same worst ratio', (109, 4.1),
            xytext=(8, 0), textcoords='offset points', color=MUTED)
ax.set_xlim(99.55, 114)
ax.set_ylim(1, 5.2)
ax.set_xticks([101, 103, 105, 107, 109, 111, 113])
ax.set_xlabel('Stock price S (strike 100, total dividends 10 in n equal parts)', color=MUTED)
ax.set_ylabel('Worst American price /\nlargest European price', color=MUTED)
ax.grid(axis='y', color=GRID, lw=0.7)
ax.set_axisbelow(True)
ax.tick_params(colors=MUTED, length=0)
for side in ('top', 'right', 'left'):
    ax.spines[side].set_visible(False)
ax.spines['bottom'].set_color(GRID)
fig.tight_layout()
fig.savefig(HERE / 'worst-ratio.png', facecolor='white')
print([round(b, 3) for b in bound[:3]])
