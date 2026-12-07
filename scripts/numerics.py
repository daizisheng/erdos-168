"""Numerical statements of the paper (Section 8 and Remark 8.2). Not part of the Lean proof.

By Theorem 1.2 (proved in Lean), tau(t) = g(t), so tau is evaluated through the formula g.
All sums are exact rational arithmetic (fractions.Fraction); run with: python3 numerics.py
"""
from fractions import Fraction
from decimal import Decimal, getcontext


def rows(t):
    """Row lengths l_0, l_1, ... of D_t, followed by four zeros."""
    out, b = [], 0
    while 3**b <= t:
        a = 0
        while 2**(a + 1) * 3**b <= t:
            a += 1
        out.append(a + 1)
        b += 1
    return out + [0, 0, 0, 0]


def colour_counts(t):
    n = [0, 0, 0]
    for b, length in enumerate(rows(t)):
        for c in range(3):
            # number of 0 <= a < length with a + 2b = c (mod 3)
            r = (c - 2 * b) % 3
            n[c] += (length - r + 2) // 3 if length > r else 0
    return n


def g(t):
    l = rows(t)
    d = [l[i] - l[i + 1] for i in range(3)]
    n = colour_counts(t)
    gamma = [0, 0, 0]
    for c in range(3):
        if d[0] == 2 and c == (l[0] - 1) % 3:
            gamma[c] = 1
        if tuple(d) == (1, 2, 2) and c == l[0] % 3:
            gamma[c] = 1
    return min(n[c] - gamma[c] for c in range(3))


def g_ceg(t):
    """The upper bound of Chung, Erdos and Graham: only the first correction."""
    l = rows(t)
    n = colour_counts(t)
    if l[0] - l[1] == 2:
        n[(l[0] - 1) % 3] -= 1
    return min(n)


V = 10**75
smooth = sorted(2**a * 3**b for a in range(250) for b in range(158) if 2**a * 3**b <= V)
print('3-smooth numbers up to 10^75:', len(smooth))                       # 19786
assert [smooth[k - 1] for k in (24, 30, 43, 45)] == [162, 324, 1296, 1536]

# rho = 1 - (1/3) sum_v (tau(v) - tau(v-1)) / v.  The partial sum S over v <= V is exact;
# the tail is at most (2(log_3 V + 1) + 3)/V < 4e-73, so rho lies in [1-(S+tail)/3, 1-S/3].
S = Fraction(0)
for v in smooth:
    jump = g(v) - g(v - 1)
    assert jump in (0, 1)
    S += Fraction(jump, v)
tail = Fraction(4, 10**73)
hi = 1 - S / 3
lo = 1 - (S + tail) / 3
getcontext().prec = 80
dec = lambda q: Decimal(q.numerator) / Decimal(q.denominator)
print('rho lies in [%s, %s]' % (str(dec(lo))[:72], str(dec(hi))[:72]))
printed = '0.800965755006558989090420326388082413224724989110284587819190456'
assert str(dec(lo)).startswith(printed) and str(dec(hi)).startswith(printed)
print('the 63 printed decimals are certified')

# Remark 8.2: the guess 1 + floor(2k/3) of GSW for k - tau(v_k), k not divisible by 3.
fails = [k for k in range(1, 5001) if k % 3 and k - g(smooth[k - 1]) != 1 + (2 * k) // 3]
print('GSW guess fails for', len(fails), 'of', sum(1 for k in range(1, 5001) if k % 3),
      'values k <= 5000; first k =', fails[0])                            # 688 of 3334, 43
assert all(k - g(smooth[k - 1]) == 2 + (2 * k) // 3 for k in fails)       # tau one less
dev = [Fraction(g(smooth[k - 1])) - Fraction(k, 3) for k in range(1, 5001)]
print('min, max of tau(v_k) - k/3 for k <= 5000:', min(dev), max(dev))   # -2, 0

# Comparison with CEG.  f(k) = tau(v_k) (their notation), d_k = v_k.
f = [None] + [g(smooth[k - 1]) if smooth[k - 1] >= 256 else None for k in range(1, 3001)]
small_jumps = [3, 9, 18, 27, 54, 81, 108, 192, 243]                      # Lemma 8.1
for k in range(1, 3001):
    if f[k] is None:
        f[k] = sum(1 for x in small_jumps if x <= smooth[k - 1])
assert f[24] == 7


def ceg_lower(fv, M):
    """CEG inequality (5): sigma > (sum_{k<M} f(k)(1/d_k - 1/d_{k+1}) + f(M)/d_M) / 3."""
    s = sum(Fraction(fv[k]) * (Fraction(1, smooth[k - 1]) - Fraction(1, smooth[k]))
            for k in range(1, M))
    return (s + Fraction(fv[M], smooth[M - 1])) / 3


print('CEG (5) with M = 50 and the true f: sigma > %.8f' % float(ceg_lower(f, 50)))  # 0.19846560
S_ceg = sum(Fraction(g_ceg(v) - g_ceg(v - 1), v) for v in smooth[:3000])
print('series with g_CEG (first 3000 terms): %.8f' % float(S_ceg / 3))  # 0.19906357
print('1 - rho = %.11f' % float(1 - hi))                                 # 0.19903424499
