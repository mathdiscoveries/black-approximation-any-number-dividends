# Proof

**Conventions.** Everything is homogeneous in money, so take K = 1. Then N = n+1, K_N = 1, K_1 = p = 1 − Δ, F_0 = S − Δ, and we write B = F_0 − K_1 = S − 1. For S > 1, a = p/B. We write s = 1 − σ and

y(t) = y_σ(t) = P(W_σ > t) for t ≥ 0,  y(t) = 1 for t < 0,  T_σ(κ) = q_σ(κ) for κ ∈ (0,1].

**Idea.** For equal quotes the cheapest semi-static hedge has call weights w_i. Such a hedge holds fixed amounts of F and of the European calls, and after exercise it also trades F (see the remark at the end of Section 3). The partial sums T_i = w_i+…+w_n satisfy a system of inequalities indexed by pairs of strikes. For fixed σ = 1−s ∈ (0,1), when the strikes fill the interval [p,1], this system becomes (1.2) below, and it has a least nonincreasing solution Q: [p,1] → [0,∞). By Lemmas 2 and 3, Q is the restriction to [p,1] of the quantile function q_σ(x) = min{t ≥ 0 : y(t) ≤ x} of the tail y(t) = P(W_σ > t). By Lemma 1, this tail is the only locally bounded function that equals 1 on (−∞,0) and satisfies the renewal equation y(t) = ∫_{t−σ}^t y for t ≥ 0. In general Q is not injective, so it has no inverse function: it vanishes at every x ∈ [p,1] with x ≥ σ. The least solution is at the same time a feasible hedge for *every* finite schedule, which gives a bound that does not depend on n.

---

## 1. The functions y_σ and T_σ

**Lemma 1.** Let 0 < σ < 1.

(a) y(t) = ∫_{t−σ}^t y(v) dv for t ≥ 0. On [0,∞), y is continuous and strictly decreasing from y(0) = σ to 0.

(b) The explicit sum in the statement holds; in particular y(t) = 1 − (1−σ)e^t for 0 ≤ t ≤ σ.

(c) Let θ > 0 be the unique solution of e^{θσ} = 1 + θ. Then e^{−θ(t+σ)} < y(t) < e^{−θt} for all t ≥ 0.

*Proof.* (a) N ≥ 1 has probability σ, and given this N − 1 has the law of N. So for t ≥ 0, P(W_σ > t) = σP(W' + σU > t), with W' a copy of W_σ and U an independent uniform variable. This equals ∫_0^σ y(t−u)du, the stated identity. Hence y is continuous on [0,∞). As W_σ = 0 exactly when N = 0 (almost surely), y(0) = σ. Given N = k ≥ 1, W_σ has a density that is positive on (0,kσ). So P(t < W_σ ≤ t') > 0 for 0 ≤ t < t', and y is strictly decreasing. It tends to 0 as W_σ < ∞.

(b) Let v(t) = (1−σ) Σ_{k≥0} (−1)^k ((t−kσ)^+)^k e^{t−kσ}/k! · 1{t ≥ kσ} for t ≥ 0, and v = 0 for t < 0. The terms with k ≥ 1 are continuous. Write f_k for the k-th term without the factor 1−σ. Then f_0' = f_0, and for k ≥ 1 and t > kσ, f_k'(t) = f_k(t) + (−1)^k (t−kσ)^{k−1}e^{t−kσ}/(k−1)! = f_k(t) − f_{k−1}(t−σ). So v'(t) = v(t) − v(t−σ) except at the points kσ, and v(0) = 1−σ. Integrating, v(t) = 1 − σ + ∫_{t−σ}^t v. Therefore 1 − v satisfies the identity in (a) and equals 1 on (−∞,0). Two locally bounded functions with this property have a difference d that vanishes on (−∞,0) and satisfies |d(t)| ≤ ∫_0^t |d|, so d = 0 by Gronwall's lemma. Hence y = 1 − v. For t ≤ σ only k = 0 contributes.

(c) (e^{θσ}−1)/θ increases strictly from σ < 1 to ∞, so θ exists and is unique. For any constant c, g(t) = c e^{−θt} satisfies ∫_{t−σ}^t g = g(t)(e^{θσ}−1)/θ = g(t). Let d(t) = e^{−θt} − y(t), or d(t) = y(t) − e^{−θ(t+σ)}. In both cases d(t) = ∫_{t−σ}^t d for t ≥ 0, d is continuous on [0,∞), and d > 0 on (−σ,0), where y = 1. So d(0) > 0. If d had a first zero t_0 > 0, then 0 = d(t_0) = ∫_{t_0−σ}^{t_0} d > 0, a contradiction. ∎

By (a), T_σ(κ) = 0 for κ ≥ σ, and on (0,σ] T_σ is the continuous strictly decreasing inverse of y. For σ = 0, W_0 = 0 and T_0 = 0.

**Lemma 2 (area identity).** Let 0 ≤ σ < 1. For 0 < κ < κ' ≤ 1,

> (1.1) ∫_κ^{κ'} (T_σ(κ) − T_σ(m)) dm ≥ σκ' − κ.

If 0 < κ < σ, equality holds for κ' = h(κ), where, with t = T_σ(κ), h(κ) = 1 if t < σ, and h(κ) = y(t−σ) if t ≥ σ. In all these cases h(κ) > κ.

*Proof.* If κ ≥ σ, the left side is 0 and σκ' ≤ σ ≤ κ. Let κ < σ, so t = T(κ) > 0 and y(t) = κ. Let Φ(κ') be the left side of (1.1) minus the right side. Its derivative t − T(κ') − σ is nondecreasing in κ', so Φ is convex on [κ,1].

*Case t < σ.* The derivative is ≤ t − σ < 0, so Φ is smallest at κ' = 1. There ∫_κ^1 (t − T(m))dm is the area of {(m,v): κ<m<1, T(m)<v<t}. For 0 < v < t, T(m) < v means m > y(v). So the area is ∫_0^t (1−y(v))dv = t − ∫_0^t y = t − (y(t) − (σ−t)) = σ − κ, by Lemma 1(a) and y = 1 on (t−σ,0). Hence Φ(1) = 0.

*Case t ≥ σ.* At h = y(t−σ) ≤ σ we have T(h) = t−σ, so the derivative of Φ vanishes at h and h is a minimum point. In the same way, ∫_κ^h (t − T(m))dm = ∫_{t−σ}^t (h − y(v))dv = σh − y(t) = σh − κ. Hence Φ(h) = 0.

So Φ ≥ 0 everywhere, with equality at h. In the first case h = 1 > κ; in the second y(t−σ) > y(t). ∎

**Lemma 3 (least solution).** Let 0 < σ < 1 and let Q: [p,1] → [0,∞) be nonincreasing with

> (1.2) ∫_κ^{κ'} (Q(κ) − Q(m)) dm ≥ σκ' − κ for all p ≤ κ < κ' ≤ 1.

Then Q ≥ T_σ on [p,1].

*Proof.* Let d = T_σ − Q. It is bounded on [p,1], and d ≤ 0 on [σ,1]∩[p,1]. If κ < σ, subtract (1.2) from the equality in Lemma 2 at κ' = h(κ): ∫_κ^{h(κ)} (d(κ) − d(m))dm ≤ 0, i.e.

> (1.3) d(κ) ≤ average of d over [κ,h(κ)].

Moreover there is δ > 0 with h(κ) − κ ≥ δ for all κ ∈ [p,σ): when t = T(κ) < σ, h(κ) − κ ≥ 1 − σ; when t ∈ [σ,T(p)], h(κ) − κ = y(t−σ) − y(t), a positive continuous function on a compact interval.

Suppose m* = sup d > 0. Then p < σ. Let c be the supremum of the κ ∈ [p,1] with sup_{[κ,1]} d = m*. Then c ≤ σ < 1. There are points κ_k with d(κ_k) → m* and κ_k → c: for each k there is a point κ_k ≥ c − 1/k with d(κ_k) > m* − 1/k, and κ_k < c + ε for large k because sup_{[c+ε,1]} d < m* for every small ε > 0. As d(κ_k) > 0 eventually, κ_k < σ. Decrease δ so that c + δ/2 < 1 and put m' = sup_{[c+δ/2,1]} d < m*. For large k, the part of [κ_k,h(κ_k)] to the left of c + δ/2 has length at most δ/2 + 1/k ≤ 3δ/4, while the whole interval has length ≥ δ. So at least a quarter of it lies where d ≤ m', and (1.3) gives d(κ_k) ≤ m* − (m*−m')/4 for all large k. This contradicts d(κ_k) → m*. ∎

**Lemma 4 (regularity).** (a) q_σ(x) is nondecreasing in σ and nonincreasing in x. (b) (σ,x) ↦ q_σ(x) is continuous on [0,1)×(0,1]. (c) For x_0 < 1, q_σ(x) → ∞ as σ → 1, uniformly in x ∈ (0,x_0].

*Proof.* (a) N and σ(U_1+…+U_k) are stochastically nondecreasing in σ. (b) By Lemma 1(b), y_σ(t) is jointly continuous on (0,1)×[0,∞), since the sum is locally finite and its terms with k ≥ 1 are continuous. Let (σ_j,x_j) → (σ,x) and t = q_σ(x). If σ = 0, then σ_j < x_j eventually and q = 0. Let σ > 0. For ε > 0, y_σ(t+ε) < x, so y_{σ_j}(t+ε) < x_j eventually and q_{σ_j}(x_j) ≤ t+ε. If t > 0 and ε < t, then y_σ(t−ε) > x, so q_{σ_j}(x_j) ≥ t−ε eventually. (c) If t = q_σ(x), then y(t) ≤ x, so Lemma 1(c) gives e^{−θ(t+σ)} < x_0, that is, t > ln(1/x_0)/θ − σ. As σ → 1, θ → 0. ∎

By Lemma 4 the minimum defining M is attained.

---

## 2. Hedges for a finite schedule

Let 0 < K_1 ≤ K_2 ≤ … ≤ K_N = 1. For s ∈ [0,1] and w = (w_1,…,w_n) ≥ 0 consider

> (H) sK_j + Σ_{i≤l<j}(K_j−K_l)w_l ≥ K_j − K_i for all 1 ≤ i < j ≤ N.

**Lemma 5.** If (H) holds, then in every market A ≤ sF_0 + (1−s)E_N + Σ_{l≤n} w_lE_l.

*Proof.* Let φ_i(x) = sx + Σ_{i≤l≤n} w_l(x−K_l)^+ + (1−s)(x−1)^+. Then φ_i(x) ≥ (x−K_i)^+ for x ≥ 0. This is clear for i = N and for x ≤ K_i. For i ≤ n and x ≥ K_i, φ_i(x) − (x−K_i) is linear between consecutive strikes, is ≥ 0 at K_i, is ≥ 0 at each K_j with j > i by (H), and has slope Σ_{l≥i}w_l ≥ 0 beyond 1.

Let τ be a stopping time and X = sF_N + Σ_l w_l(F_l−K_l)^+ + (1−s)(F_N−1)^+. Drop the terms with l < τ, and use optional sampling and conditional Jensen for l ≥ τ. This gives E[X] ≥ E[φ_τ(F_τ)] ≥ E[(F_τ−K_τ)^+]. The left side is sF_0 + (1−s)E_N + Σw_lE_l. ∎

**Partial sums.** Put T_i = Σ_{i≤l≤n}w_l and T_N = 0. Summation by parts gives Σ_{i≤l<j}(K_j−K_l)w_l = Σ_{m=i+1}^j (K_m−K_{m−1})(T_i−T_m). So (H) with w ≥ 0 is equivalent to T_1 ≥ … ≥ T_N = 0 and

> (H') Σ_{m=i+1}^j (K_m−K_{m−1})(T_i−T_m) ≥ (1−s)K_j − K_i for all i < j.

**Lemma 6 (universal hedge).** For σ ∈ [0,1) and s = 1−σ, the numbers T_i = T_σ(K_i) satisfy (H').

*Proof.* T_σ(K_N) = T_σ(1) = 0. As T_σ is nonincreasing, T_σ(K_m) ≤ T_σ(x) for x ≤ K_m, so the left side of (H') is at least ∫_{K_i}^{K_j}(T_σ(K_i)−T_σ(x))dx. By (1.1) this is ≥ σK_j − K_i. If K_i = K_j, the right side of (H') is ≤ 0 and the left side is 0. ∎

**Proof of Theorem 3.** Lemmas 5 and 6 with w_i = T_σ(K_i) − T_σ(K_{i+1}). ∎

**Proof of Theorem 1(2).** Let S > 1 and let b = 𝔹 = max_iE_i. By Jensen b ≥ E_1 ≥ F_0 − K_1 = B > 0. For σ ∈ [0,1), Lemmas 5 and 6 give

> (2.1) A/b ≤ s F_0/b + (1−s) + Σ_l w_l = 1 + s(F_0−b)/b + T_σ(K_1) ≤ 1 + s(F_0−B)/B + q_σ(p) = 1 + a(1−σ) + q_σ(p),

since F_0 − B = K_1 = p. Minimise over σ. ∎

(2.1) also holds when some strikes coincide; this is used in Section 6.

---

## 3. The ratio for a fixed schedule

For s ∈ [0,1] let τ(s) be the minimum of Σ_lw_l over w ≥ 0 satisfying (H). It is the value of a linear program with s in the right-hand side. For every s ∈ [0,1], s = 0 included, w = (1,…,1) is feasible: the term l = i alone gives Σ_{i≤l<j}(K_j−K_l)w_l ≥ K_j−K_i. Also Σ_lw_l ≥ 0 for w ≥ 0. So the program is feasible and bounded below, and its value τ(s) is finite (0 ≤ τ(s) ≤ n) and attained. By linear programming duality,

τ(s) = max Σ_{i<j}((1−s)K_j−K_i)x_{ij} over x ≥ 0 with Σ_{i≤l<j}(K_j−K_l)x_{ij} ≤ 1 for all l ≤ n.

The set of these x does not depend on s. It contains 0, and it is bounded, since the constraint l = i gives x_{ij} ≤ 1/(K_j−K_i). So it is a polytope, the maximum is attained at one of its finitely many vertices, and τ is the maximum of finitely many affine functions of s. Hence τ is convex and continuous on the closed interval [0,1]. It is nonincreasing, because increasing s relaxes (H).

**Proposition 7.** If S > 1, then R(D_1,…,D_n) = 1 + min_{0≤s≤1}[as + τ(s)].

*Proof.* "≤" is the computation (2.1) for an arbitrary w satisfying (H). For "≥" we construct markets.

**Ladder markets.** Let finitely many types ω have weights q(ω) > 0 with sum 1, and paths z_1(ω) ≥ … ≥ z_N(ω) > 0 with z_i(ω) ≤ 1/K_i and Σ_ωq(ω)z_1(ω) ≤ 1/F_0. At date 1 reveal ω and set F_1 = 1/z_1(ω) with probability F_0q(ω)z_1(ω); set F_1 = 0 with the remaining probability. The value 0 is absorbing. From 1/z_i(ω) at date i ≤ n move to 1/z_{i+1}(ω) with probability z_{i+1}(ω)/z_i(ω), otherwise to 0. This is a nonnegative martingale started at F_0. Type ω is alive at date i with probability F_0q(ω)z_i(ω) and then pays 1/z_i(ω) − K_i ≥ 0. So

> (3.1) E_i = F_0Σ_ωq(ω)(1−K_iz_i(ω)),  A = F_0Σ_ωq(ω)max_i(1−K_iz_i(ω)).

For A: given ω, the only later information is whether the path is still alive, and exercise at 0 pays 0. So a stopping time amounts to one exercise date per type.

**Linear programming duality.** Replacing s > 1 by s = 1, w = 0 keeps (H) and lowers the cost, so the minimum in the proposition equals the minimum over all s ≥ 0, w ≥ 0 with (H). By duality, after scaling the multipliers by B, there are x_{ij} ≥ 0 (i<j) with

> (3.2) Σ_{i<j}K_jx_{ij} ≤ p,  Σ_{i≤l<j}(K_j−K_l)x_{ij} ≤ B for l ≤ n,  Σ_{i<j}(K_j−K_i)x_{ij} = B·min_{0≤s≤1}[as+τ(s)].

**Types.** Let u_i = p/(K_iF_0). Then u_1 = 1/F_0, u_1 > … > u_N > 0, u_i < 1/K_i and F_0(1−K_iu_i) = B. Take the following types, omitting those with weight 0.

| type | weight | path z_l |
|---|---|---|
| (i,j) | K_jx_{ij}/F_0 | 1/K_j for i ≤ l ≤ j, otherwise 1/K_l |
| last | B/F_0 | 1/K_l for l ≤ n, and z_N = 0 |
| rest | 1 − B/F_0 − ΣK_jx_{ij}/F_0 | 1/K_l |

By (3.2) and F_0 = B+p the weights are ≥ 0 with sum 1. Let m_l = Σ_ωq(ω)z_l(ω). For l ≤ n, 1−K_lm_l = Σ_{i≤l<j}(K_j−K_l)x_{ij}/F_0 ≤ B/F_0 = 1−K_lu_l, so m_l ≥ u_l. Also 1−K_Nm_N = B/F_0, so m_N = u_N.

**Absorbing slack.** Let z'_N = z_N and, for i = n,…,1, z'_i = (1−ϑ_i)z'_{i+1} + ϑ_iz_i, with ϑ_i ∈ [0,1] such that z'_i has mean u_i. This is possible because the mean of z'_{i+1} is u_{i+1} ≤ u_i ≤ m_i. By induction z'_{i+1} ≤ z_{i+1} ≤ z_i, so z'_{i+1} ≤ z'_i ≤ z_i ≤ 1/K_i. For ε ∈ (0,1) let z^ε_i = (1−ε)z'_i + εu_i. These paths are positive, nonincreasing, at most 1/K_i, and have means u_i with u_1 = 1/F_0. So they define a ladder market. By (3.1) all its quotes are F_0(1−K_iu_i) = B.

Exercise type (i,j) at date i, type "last" at date N, and type "rest" at any date (value ≥ 0). Since z' ≤ z and 1−K_iu_i ≥ 0,

A ≥ (1−ε)[Σ_{i<j}K_jx_{ij}(1−K_i/K_j) + B] = (1−ε)B(1 + min_s[as+τ(s)]).

Let ε → 0. ∎

This also shows:

> (3.3) the supremum R(D_1,…,D_n) is approached by markets in which every quote E_i equals B = S − K.

**Proof of Theorem 1(1).** Let S ≤ 1, i.e. F_0 ≤ K_1. Always A ≤ E[Σ_i(F_i−K_i)^+] = Σ_iE_i ≤ (n+1)𝔹. For equality, let Σ = Σ_{i≤n}K_{i+1}/D_i and choose b > 0 with (1+Σ)b < F_0. Take these types.

- Type i ≤ n: weight K_{i+1}b/(D_iF_0), path z_i = 1/K_{i+1} and z_l = 1/K_l for l ≠ i.
- Type "last": weight r, path z_l = 1/K_l for l ≤ n, z_N = ζ, with r slightly larger than b/F_0 and ζ ∈ (0,1) defined by r(1−ζ) = b/F_0.
- Type "rest": the remaining (positive) weight, path z_l = 1/K_l.

All paths are positive, nonincreasing and at most 1/K_l, and Σq z_1 ≤ 1/K_1 ≤ 1/F_0. So this is a ladder market. By (3.1), for l ≤ n only type l contributes to E_l, and E_l = (K_{l+1}b/D_l)(1−K_l/K_{l+1}) = b. Also E_N = F_0r(1−ζ) = b, and A = nb + b. ∎

**Remark (the hedge is semi-static).** This remark explains the word "hedge"; no proof uses it. A semi-static hedge holds fixed amounts of cash, of F and of the European calls from time 0 on, and it may also trade F at the dates 1,…,N. It is a superhedge if on every path, whatever the exercise date, it pays at least the exercise value.

*Lemma 5 gives a superhedge.* Let (s,w) satisfy (H). Hold s units of F, w_l calls with strike K_l and date l for l ≤ n, and w_N := 1−s calls with strike K_N = 1 and date N. Suppose that exercise takes place at date i at the price F_i = x. Sell the s units of F. For each call held with l ≥ i and K_l < x, sell one more unit of F at date i and buy it back at date l. Such a call and its trade together pay (F_l−K_l)^+ + x − F_l ≥ x − K_l, and every other call pays at least 0. So the total is at least sx + Σ_{l≥i}w_l(x−K_l)^+ = φ_i(x) ≥ (x−K_i)^+, with φ_i as in the proof of Lemma 5. The trades after exercise are needed in general: for s = 1, w = 0 the untraded position is worth 0 if F falls to 0 after a profitable exercise.

*For equal quotes the cheapest superhedge has this form.* Let E_1 = … = E_N = b > 0. Then b ≥ F_0−K_1 by Jensen, and b < F_0 because (x−K_i)^+ < x for x > 0. Put α = (F_0−b)/b. The superhedge above costs sF_0 + (1−s)b + bΣ_{l≤n}w_l = b(1+αs+Σ_{l≤n}w_l), and its least cost is C = b(1+min_{0≤s≤1}[αs+τ(s)]). The construction in the proof of Proposition 7 works with F_0−b, b and α in place of p, B and a. Indeed u_i = (F_0−b)/(K_iF_0) satisfies u_1 ≤ 1/F_0, u_i < 1/K_i and F_0(1−K_iu_i) = b, and the other steps are unchanged. So there are ladder markets with all quotes equal to b and American prices at least (1−ε)C for every ε ∈ (0,1). In a ladder market F takes finitely many values, so trading F has mean gain 0, and the cost of any semi-static superhedge is at least the American price. Its cost depends only on F_0, b and the amounts held at time 0. So it is at least C.

---

## 4. Many small dividends

**Proposition 8.** Fix p and s ∈ (0,1), and σ = 1−s. Along schedules with total Δ and max_iD_i → 0, τ(s) → q_σ(p).

*Proof.* By Lemma 6, τ(s) ≤ T_σ(K_1) = q_σ(p). Let w be optimal for τ(s) in a schedule of the sequence, with partial sums T_i. Define a nonincreasing step function by Q(p) = T_1 and Q(x) = T_i for x ∈ (K_{i−1},K_i]. Its values lie in [0,q_σ(p)]. By Helly's theorem every subsequence has a further subsequence along which Q converges pointwise on [p,1] to a nonincreasing function Q_∞ ≥ 0. Let p ≤ κ < κ' ≤ 1. For κ > p let i be the index with κ ∈ (K_{i−1},K_i], and for κ = p let i = 1. Let j be the index with κ' ∈ (K_{j−1},K_j]. Then i < j once max D is small, Q(κ) = T_i, and (H') reads

(K_j−K_i)Q(κ) − ∫_{K_i}^{K_j}Q(x)dx ≥ σK_j − K_i.

In the limit K_i → κ and K_j → κ', and by dominated convergence Q_∞ satisfies (1.2). Lemma 3 gives Q_∞(p) ≥ T_σ(p) = q_σ(p). So along the subsequence τ(s) = Q(p) → Q_∞(p) ≥ q_σ(p), and equality holds by the upper bound. As the subsequence was arbitrary, the claim follows. ∎

**Corollary 9.** s ↦ q_{1−s}(p) is convex on (0,1), as a pointwise limit of convex functions.

**Proof of Theorem 1(3).** Take a sequence of schedules with max D → 0, and let s_ν minimise as+τ_ν(s) for the ν-th one. By Theorem 1(2) it suffices to show liminf(as_ν+τ_ν(s_ν)) ≥ M−1. Pass to a subsequence that attains the liminf and has s_ν → s̄ ∈ [0,1].

- If s̄ = 1, the limit is at least a, the value of the bracket in M at σ = 0, so it is ≥ M−1.
- If s̄ < 1, let s' ∈ (s̄,1). For large ν, τ_ν(s_ν) ≥ τ_ν(s') → q_{1−s'}(p). Let s' ↓ s̄. By Lemma 4 the lower limit of τ_ν(s_ν) is at least q_{1−s̄}(p) if s̄ > 0, and is +∞ if s̄ = 0. The case s̄ = 0 is impossible since as_ν+τ_ν(s_ν) ≤ M−1. If s̄ > 0, the limit is at least as̄+q_{1−s̄}(p) ≥ M−1.

So R(D_1,…,D_n) → M. With Theorem 1(2), M is the supremum over all schedules and markets. ∎

**Proof of Theorem 1(4).** For σ ≤ p, q_σ(p) = 0. So the bracket f(σ) = a(1−σ)+q_σ(p) satisfies f(p) = a(1−p) = λ, and σ = p is its minimiser on [0,p].

*λ ≤ 1.* By Theorem 1(2), R ≤ M ≤ 1+f(p) = 1+λ. Conversely let w satisfy (H) for some s ∈ [0,1]. The constraint i = 1, j = N gives (1−p)Σ_lw_l ≥ Σ_l(1−K_l)w_l ≥ (1−s) − p. As a = λ/(1−p) ≤ 1/(1−p),

- if 1−s ≥ p: as+Σw_l ≥ as + (1−s−p)/(1−p) ≥ as + a(1−s−p) = λ;
- if 1−s < p: as+Σw_l ≥ as > a(1−p) = λ.

By Proposition 7, R ≥ 1+λ. Hence R = M = 1+λ.

*λ > 1.* For σ slightly above p, Lemma 1(b) gives q_σ(p) = ln((1−p)/(1−σ)), whose derivative at σ = p+ is 1/(1−p) < a. So f decreases to the right of p, and every minimiser σ* of f satisfies σ* > p. Let s* = 1−σ* and T_i = T_{σ*}(K_i), which satisfies (H') by Lemma 6. As K_1 = p < σ*, the function T_{σ*} is strictly decreasing on [K_1,min(K_2,σ*)]. Hence T_1 > T_2, and (K_2−K_1)(T_1−T_2) > ∫_{K_1}^{K_2}(T_1−T_{σ*}(x))dx. So every constraint (H') with i = 1 holds strictly. The constraints with i ≥ 2 do not involve T_1. Lowering T_1 slightly therefore keeps feasibility, so τ(s*) < q_{σ*}(p). By Proposition 7, R ≤ 1+as*+τ(s*) < M. ∎

---

## 5. Proof of Theorem 2

**(1)** If λ = 1, then M = 2 = 2+ln λ by Theorem 1(4). Let λ > 1. Then a > λ > 1.

First suppose ln λ < 1−1/a. Put σ_0 = 1−1/a ∈ (0,1). For σ near σ_0, t(σ) = ln((1−p)/(1−σ)) is near ln((1−p)a) = ln λ ∈ (0,σ_0). So 0 < t(σ) < σ, and Lemma 1(b) gives y_σ(t(σ)) = p, i.e. q_σ(p) = t(σ). In terms of s = 1−σ, the bracket is as + ln(1−p) − ln s near s = 1/a, and its derivative vanishes at s = 1/a. By Corollary 9 the bracket is convex in s on (0,1), so s = 1/a is a global minimiser there; by continuity (Lemma 4) the value at s = 1 is not smaller. The minimum is 1 + ln((1−p)a) = 1+ln λ. So M = 2+ln λ.

Now suppose ln λ = 1−1/a. Keep p fixed and let a' ↑ a. The function a' ↦ ln(a'(1−p)) − 1 + 1/a' has derivative 1/a' − 1/a'^2 > 0 for a' > 1, so the previous case applies to a' < a close to a. For fixed p, M is one plus an infimum of affine functions of a, so it is concave and finite, hence continuous in a > 0. Let a' ↑ a. ∎

**(2)** Let L = ln(1/p) > 0. For σ ∈ (0,1) let θ be as in Lemma 1(c) and r = 1+θ, so σ = ln r/(r−1). The map r ↦ ln r/(r−1) is a decreasing bijection from (1,∞) onto (0,1). Lemma 1(c) gives

> (5.1) L/θ − σ < q_σ(p) < L/θ.

Indeed, let t = q_σ(p). If t > 0, then y(t) = p, and both bounds follow from Lemma 1(c). If t = 0, the upper bound is L/θ > 0, and the lower one follows from e^{−θσ} < y(0) ≤ p.

Put g(r) = a(1−ln r/(r−1)) + L/(r−1), r > 1. Then (r−1)²g'(r) = a(ln r+1/r−1) − L. The function ln r+1/r−1 increases strictly from 0 to ∞ on (1,∞). So g has a unique minimiser r*, with L = a(ln r*+1/r*−1), i.e. ρ = 1/r* is the root in the statement. Substituting, g(r*) = a + (L−a ln r*)/(r*−1) = a + a(1/r*−1)/(r*−1) = a(1−ρ) = G−1.

- *Upper bound.* At the σ corresponding to r*, (5.1) gives M−1 ≤ a(1−σ)+q_σ(p) < g(r*) = G−1.
- *Lower bound.* Let σ minimise the bracket. If σ = 0, then M−1 = a > a(1−ρ) = G−1. If σ > 0, (5.1) gives M−1 > g(r)−σ > (G−1)−1.

So G−1 < M < G. ∎

**(3)** Fix p and let a = p/(S−1) → ∞. Put η = L/a → 0 and δ = 1−ρ. Then −δ−ln(1−δ) = η, i.e. δ²/2+δ³/3+… = η. So δ → 0 and δ = √(2η)+O(η). Hence G−1 = aδ = √(2aL)+O(1), and by (2) M = √(2aL)+O(1). In the original units 2aL = 2(K−Δ)ln(K/(K−Δ))/(S−K). ∎

---

## 6. Proof of Theorem 4

**Upper bound, S > 1.** Here 𝔹 ≥ E_0 = F_0−p = B > 0. Let 0 = t_1 < … < t_N = T be a grid. The process (F_{t_i}) is a market in the discrete sense with strikes k(t_1) ≤ … ≤ k(t_N) = 1 and k(t_1) = p. By (2.1), which allows equal strikes and uses only max_iE_{t_i} ≥ B, every stopping time τ' with values in the grid satisfies

E[(F_{τ'}−k(τ'))^+] ≤ M·max_iE_{t_i} ≤ M𝔹.

Given a stopping time τ, let τ_ν be the smallest point of the ν-th grid that is ≥ τ, for grids with mesh tending to 0. These are stopping times with τ_ν → τ and τ_ν ≥ τ. By right-continuity of F, continuity of k and Fatou's lemma, E[(F_τ−k(τ))^+] ≤ liminf E[(F_{τ_ν}−k(τ_ν))^+] ≤ M𝔹. So A ≤ M𝔹.

**Embedding.** Let t_1 ∈ (0,T) with p' = k(t_1) < 1. Let p' = κ_1 < … < κ_N = 1 and t_i = min{t ≥ t_1: k(t) = κ_i}; then t_1 < … < t_N ≤ T by continuity of k. Take a discrete market (F_0,F_1',…,F_N') with strikes κ_i and put F_t = F_0 on [0,t_1), F_t = F_i' on [t_i,t_{i+1}), and F_t = F_N' on [t_N,T], with the corresponding piecewise constant filtration. This is a right-continuous martingale. Its American price is at least the discrete one. Since k is nondecreasing, E_t ≤ E_{t_i} on [t_i,t_{i+1}), and E_t = E_{t_N} for t ≥ t_N. For t < t_1, E_t = (F_0−k(t))^+ ≤ (F_0−p)^+.

**Lower bound, S > 1.** Take t_1 so small that p' < min(1,F_0). The discrete problem with strikes κ_i and initial value F_0 has total dividend 1−p', in-the-money amount B' = F_0−p' ≤ B, and constant M' = 1+min_σ[a'(1−σ)+q_σ(p')] with a' = p'/B'. By Theorem 1(3) and (3.3), for each ε > 0 there are strikes κ_i and a discrete market with all quotes equal to B' and American price at least (M'−ε)B'. The embedded market has 𝔹 ≤ max(B',B) = B and A ≥ (M'−ε)B'. So the supremum of A/𝔹 is at least (M'−ε)B'/B.

Let t_1 ↓ 0. Then p' → p, B' → B and a' → a. Also M' → M: for p' close to p, Lemma 4(c) confines the minimisers to σ ∈ [0,σ_1] with a fixed σ_1 < 1, and on this compact interval the bracket converges uniformly by Lemma 4(b). Let ε → 0.

**The case S ≤ 1.** Then F_0 ≤ p. Take any t_1 ∈ (0,T) with p' < 1, any n ≥ 1 and any κ_1 < … < κ_{n+1} as above. As F_0 ≤ p ≤ p', the proof of Theorem 1(1) gives a discrete market with all quotes equal to b > 0 and American price (n+1)b. In the embedded market E_t = 0 for t < t_1, so 𝔹 = b and A ≥ (n+1)b. As n is arbitrary, the supremum is +∞. ∎

---

## 7. Numerical values and computer checks

*K = 100, Δ = 10, S = 105, D = (5,5).* Here B = 5 and a = 18. In (H), s = 1/20, w = (1/2,0) is feasible with cost 18/20+1/2 = 7/5. In (3.2), x_{13} = B/10, x_{23} = 2B/25, x_{12} = 0 (strikes and x in units with K = 100) is feasible, with value 10·B/10+5·2B/25 = 7B/5. So R = 12/5. Also ln 1.8 ≈ 0.588 ≤ 1−1/18, so M = 2+ln 1.8.

*S ≥ 109.* λ = 9/(S−100) ≤ 1, and Theorem 1(4) applies.

A separate program, which is not part of this package and is not used in the proof, checks on finitely many instances: the renewal equation and explicit tail formula; the area identity; the exponential bounds; feasibility of the universal hedge; the hedge bound on 1500 random trees; R ≤ M with equality for λ ≤ 1 and strict inequality for λ > 1 on 250 random schedules; the closed forms; convergence of R to M; explicit markets with all quotes S − K and price (up to 10⁻⁴ relative) R·(S − K); and exact rational markets with ratio n+1 for S ≤ K.

**Relation to known work.** Semi-static superhedging of American claims by European options, its linear programming dual and the gain from extra information are due to Neuberger (2007), Hobson and Neuberger (arXiv:1604.02269) and Aksamit, Deng, Obłój and Tan (arXiv:1604.05517). The explicit M/D/1 waiting-time distribution is classical (Erlang), as are the exponential bounds in Lemma 1(c) (Cramér–Lundberg, Kingman).

**Closing remark: from the price bound to a semi-static hedge.** Lemma 5 is an inequality between prices. Its position consists of s units of F, w_l calls with date l and strike K_l for each l ≤ n, and 1−s calls with date N and strike 1. If it is left unchanged after exercise, it need not cover the payoff on every path. For K = 100, S = 105 and D = (5,5), take s = 1/20 and w = (1/2,0), as in Section 7. In the original units the calls have strikes 90, 95 and 100. On the path (F_1,F_2,F_3) = (95,0,0) this position pays 5/2, and exercise at date 1 pays 5. The position covers the payoff on every path with F ≥ 0 once F is also traded after exercise. Suppose that exercise takes place at date i at the price F_i = x. Sell the s units of F at this price. For each unit of a call with date l ≥ i and strike K_l < x that the position holds, sell one more unit of F at x and buy it back at date l. That call and this trade together pay (F_l−K_l)^+ − (F_l−x) ≥ x − K_l, and every other call pays at least 0. So the position and the trades pay at least φ_i(x) ≥ (x−K_i)^+, with φ_i from the proof of Lemma 5. No claim above uses this remark.
