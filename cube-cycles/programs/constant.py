"""Exact check of the constant 0.2105 (standard library only, rational arithmetic).

Notation: mu = 9/5, s = 1 - exp(-mu), lam = mu/s, and D, E are independent
Poisson(mu) variables conditioned to be positive (xi, eta in the paper).
F(y) = (lam-1) log(1-y) + E log(1 + y(DE-1)) (Psi in the paper),  P = s^2 max F,
loss = 1 - (lam/4)(1 + log(4/lam) - P) (beta in the paper).
Prints rigorous bounds; asserts loss < 0.2105.
"""
from fractions import Fraction as Q
from math import factorial

SCALE = 10**30


def down(x):
    return Q(x.numerator * SCALE // x.denominator, SCALE)


def up(x):
    return -down(-x)


def log_near(x):
    """Bounds for log x, 1 <= x <= 2: series of 2 artanh((x-1)/(x+1))."""
    u = (x - 1) / (x + 1)
    lo = 2 * sum(down(u**j) / j for j in range(1, 60, 2))
    return down(lo), up(2 * sum(up(u**j) / j for j in range(1, 60, 2))
                        + 2 * u**61 / (61 * (1 - u * u)))


LOG2 = log_near(Q(2))


def log(x):
    assert x >= 1
    k = 0
    while x > 2:
        x, k = x / 2, k + 1
    a, b = log_near(x)
    return a + k * LOG2[0], b + k * LOG2[1]


mu, y, n = Q(9, 5), Q(244433, 1000000), 24
w = [mu**i / factorial(i) for i in range(n + 2)]
Zlo = sum(w[1:n + 1])                       # exp(mu) - 1
Zhi = Zlo + w[n + 1] / (1 - mu / (n + 2))
slo, shi = down(Zlo / (1 + Zlo)), up(Zhi / (1 + Zhi))
lamlo, lamhi = mu / shi, mu / slo

# 0 <= log(1+y(DE-1)) <= DE and 0 <= (DE-1)/(1+y(DE-1)) <= DE.  On max(D,E) > n the
# expectation of DE is at most 2 lam E[D; D>n], and E[D; D>n] = mu Pr(Poisson >= n)/Z.
tail = up(2 * lamhi * mu * (w[n] / (1 - mu / (n + 1))) / Zlo)
S = T = T_lo = Q(0)
for i in range(1, n + 1):
    for j in range(i, n + 1):
        m = (1 if i == j else 2) * w[i] * w[j]
        x = 1 + y * (i * j - 1)
        S += up(m * log(x)[1])
        T += up(m * (i * j - 1) / x)
        T_lo += down(m * (i * j - 1) / x)

log1 = log(1 / (1 - y))                     # -log(1-y)
Fhi = S / Zlo**2 + tail - (lamlo - 1) * log1[0]
Dhi = T / Zlo**2 + tail - (lamlo - 1) / (1 - y)
Dlo = T_lo / Zhi**2 - (lamhi - 1) / (1 - y)
slope = max(abs(Dhi), abs(Dlo))
# F'' <= -(lam-1), so max F <= F(y) + F'(y)^2 / (2(lam-1)).
maxF = Fhi + slope**2 / (2 * (lamlo - 1))
P = shi**2 * maxF
loss = 1 - lamlo / 4 * (1 + log(4 / lamhi)[0] - P)

for name, v in (("max F", maxF), ("|F'(y)|", slope), ("P", P), ("loss", loss)):
    print(f"{name} < {float(up(v)) + 1e-12:.12f}")
assert P < Q(153389, 10**6) and loss < Q(2105, 10**4)
print("loss < 0.2105 verified")
