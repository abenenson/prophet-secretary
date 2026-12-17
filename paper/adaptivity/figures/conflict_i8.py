"""Thresholds on the instance I_8 of the paper (Barrier/Result.lean, instance8).

Run from the repository root:  python3 -I paper/figures/conflict_i8.py
It writes paper/figures/conflict_i8.dat and prints the summary values.
Standard library only; it runs in a few seconds.

Instance: a sure offer a = 0.822 and N = 10^8 identical competitors.  Each
competitor offers each of the eight prices below with probability p/N,
p = 43/800, the jackpot K = 10^16 with probability 1/(NK), and zero
otherwise.  In remaining time t = j/N the Bellman values converge as N grows
to the solutions of

    A' = 1 + p * sum_k (v_k - A)_+,                       A(0) = 0,
    Z' = max(a, A) + t + p * sum_k (t v_k - Z)_+,         Z(0) = 0,

where A is the value once the sure offer has passed and B = Z/t is the value
while it is pending.  The upper comparison bounds hold with equality.  An
adaptive policy accepts a price v iff v >= A (sure offer passed) or v >= B
(sure offer pending).

A first-eligible date rule cannot see whether the sure offer has passed.  For
the comparison we take the rules that accept the sure offer exactly when it
arrives with remaining time at most s and use one price cutoff at each date.
For fixed s, with Q(t) = 1 - max(0, s - t) and Phi the payment collected
after remaining time t (unconditional on the sure offer),

    Phi' = Q (1 + p * sum_{accepted} v_k) + a [t <= s] - p * #accepted * Phi,

and the pointwise optimal cutoff accepts v_k iff v_k >= Phi/Q.  We maximize
Phi(1) over s.  The integration is classical RK4 with 20000 steps, split at
t = s for the first-eligible rule; doubling the steps changes the printed
values by less than 1e-9.
"""

from pathlib import Path

A_SURE = 0.822
PRICES = [1.192, 1.222, 1.253, 1.282, 1.316, 1.349, 1.383, 1.420]
P = 43 / 800
STEPS = 20000


def rk4(f, y, n=STEPS, t0=0.0, t1=1.0):
    """Integrate y' = f(t, y) on [t0, t1] in n steps; return the list of (t, y)."""
    h = (t1 - t0) / n
    t = t0
    out = [(t, y)]
    for k in range(n):
        k1 = f(t, y)
        k2 = f(t + h / 2, [a + h / 2 * b for a, b in zip(y, k1)])
        k3 = f(t + h / 2, [a + h / 2 * b for a, b in zip(y, k2)])
        k4 = f(t + h, [a + h * b for a, b in zip(y, k3)])
        y = [a + h / 6 * (b + 2 * c + 2 * d + e) for a, b, c, d, e in zip(y, k1, k2, k3, k4)]
        t = t0 + (k + 1) * h
        out.append((t, y))
    return out


def adaptive(t, y):
    a, z = y
    da = 1 + P * sum(max(v - a, 0.0) for v in PRICES)
    dz = max(A_SURE, a) + t + P * sum(max(t * v - z, 0.0) for v in PRICES)
    return [da, dz]


def first_eligible(s, n=STEPS):
    """Integrate Phi on [0, s] and [s, 1] separately, so that the jump of
    the sure-offer term at t = s falls on a grid point."""
    def piece(before):
        def f(t, y):
            (phi,) = y
            q = 1 - (s - t) if before else 1.0
            acc = [v for v in PRICES if q * v >= phi]
            return [q * (1 + P * sum(acc)) + (A_SURE if before else 0.0)
                    - P * len(acc) * phi]
        return f
    m = max(1, round(n * s))
    left = rk4(piece(True), [0.0], m, 0.0, s)
    right = rk4(piece(False), left[-1][1], max(1, n - m), s, 1.0)
    return left + right[1:]


def best_s():
    """Golden-section search for the sure-offer cutoff s (unimodal in practice)."""
    lo, hi = 0.0, 1.0
    g = (5 ** 0.5 - 1) / 2
    val = lambda s: first_eligible(s, 4000)[-1][1][0]
    c, d = hi - g * (hi - lo), lo + g * (hi - lo)
    fc, fd = val(c), val(d)
    for _ in range(40):
        if fc < fd:
            lo, c, fc = c, d, fd
            d = lo + g * (hi - lo)
            fd = val(d)
        else:
            hi, d, fd = d, c, fc
            c = hi - g * (hi - lo)
            fc = val(c)
    return (lo + hi) / 2


def main():
    ad = rk4(adaptive, [0.0, 0.0])
    s = best_s()
    fe = first_eligible(s)
    opt = ad[-1][1][1]
    fe_pay = fe[-1][1][0]
    lines = ["# u = elapsed time; A = threshold after the sure offer has passed;",
             "# B = threshold while it is pending; F = illustrated first-eligible cutoff",
             "u A B F"]
    fe_at = lambda u: min(fe, key=lambda r: abs(r[0] - u))
    for k in range(0, STEPS + 1, STEPS // 400):
        t, (a, z) = ad[k]
        _, (phi,) = fe_at(t)
        b = z / t if t > 0 else A_SURE
        q = 1 - max(0.0, s - t)
        lines.append(f"{1 - t:.6f} {a:.9f} {b:.9f} {phi / q:.9f}")
    out = Path(__file__).with_name("conflict_i8.dat")
    out.write_text("\n".join(lines) + "\n")
    cross = next(1 - t for t, (a, _) in ad if a >= A_SURE)
    print(f"adaptive value B(1) = {opt:.9f}")
    print(f"illustrated first-eligible value = {fe_pay:.9f} at s = {s:.6f}")
    print(f"adaptive accepts the sure offer from elapsed time {cross:.6f}")
    print(f"benchmark lower bound 1.992992225: ratios {opt / 1.992992226:.6f}, "
          f"{fe_pay / 1.992992225:.6f}")


if __name__ == "__main__":
    main()
