#!/usr/bin/env python3
"""Adversarial probe for the unthresholded-486 counterexample.

Checks the three structural claims of the proof by direct computation in
exact rational arithmetic, and evaluates the asymptotic bounds at the
constants the theorem actually uses. Refutation-oriented: every check
prints FAIL loudly and the script exits nonzero if any claim breaks.
"""
from fractions import Fraction as F
import math, sys

fails = []
def check(name, ok, detail=""):
    print(f"[{'PASS' if ok else 'FAIL'}] {name}" + (f"  {detail}" if detail else ""))
    if not ok: fails.append(name)

# ---- small-scale instantiation (C=D=3 so one epoch is computable) ----
C = D = 3
EPS_K = 100                      # n_j = EPS_K * 2^j * b_j
a1 = 3
b1 = a1 ** C                     # 27
c1 = b1 ** D                     # 19683
n1 = EPS_K * 2 * b1              # 5400
X1 = set(range(a1, b1 + 1))      # residues a1..b1 mod n1

print(f"epoch 1: a={a1} b={b1} c={c1} n={n1} |X|={len(X1)} delta={len(X1)}/{n1}")

def deleted(m):
    """m is removed by modulus n1 iff m mod n1 lies in X1."""
    return (m % n1) in X1

B = [m for m in range(1, c1) if not deleted(m)]
Bset = set(B)

# Claim 1: the whole block [a1,b1] is gone.
check("Step 1: block fully deleted",
      all(m not in Bset for m in range(a1, b1 + 1)),
      f"block=[{a1},{b1}]")

# Claim 2: later blocks cannot touch earlier integers.
# a2 > c1, n2 = EPS_K*4*b2 with b2 = a2^C; verify no m < c1 is hit.
a2 = c1 + 1
b2 = a2 ** C
n2 = EPS_K * 4 * b2
X2lo, X2hi = a2, b2
bad = [m for m in range(1, c1) if X2lo <= (m % n2) <= X2hi]
check("Step 2: later block deletes nothing earlier", not bad,
      f"n2={n2} checked m<{c1}")

# Claim 3: collateral bound  sum_{m in E, m<x} 1/m <= delta*(1+log x)
delta = F(len(X1), n1)
collateral = [m for m in range(n1, c1) if deleted(m)]
lhs = sum(F(1, m) for m in collateral)
rhs = delta * (1 + F(math.floor(math.log(c1) * 10**9), 10**9))
check("Step 3: collateral bound (C)", lhs <= rhs,
      f"lhs={float(lhs):.6f} rhs={float(rhs):.6f} |collateral|={len(collateral)}")

# ---- the two averages, exactly ----
def logsum(bound):
    return sum(F(1, m) for m in B if m < bound)

L_b = float(logsum(b1)) / math.log(b1)
L_c = float(logsum(c1)) / math.log(c1)
print(f"\nL_B(b1) = {L_b:.4f}   L_B(c1) = {L_c:.4f}   rise = {L_c - L_b:.4f}")
check("mechanism: average falls then rises", L_c > L_b,
      "one epoch only; separation is asymptotic, not visible at C=3")

# Step 4 bound must hold at this scale
check("Step 4 bound holds", L_b <= 1/C + 1/math.log(b1),
      f"{L_b:.4f} <= {1/C + 1/math.log(b1):.4f}")

# ---- asymptotic bounds at the theorem's real constants ----
Ct = Dt = 10; eps = F(1, 100)
liminf_bound = F(1, Ct)
limsup_bound = 1 - F(1, Dt) - eps
print(f"\nat C=D=10, eps=1/100:  liminf <= {liminf_bound} = {float(liminf_bound):.3f}"
      f"   limsup >= {limsup_bound} = {float(limsup_bound):.3f}")
check("theorem constants separate", liminf_bound < limsup_bound)
check("stated 8/9 is below the limsup bound", F(8,9) <= limsup_bound,
      f"8/9={float(F(8,9)):.4f} <= {float(limsup_bound):.4f}")
check("sum of deltas <= eps", sum(F(1,100)*F(1,2**j) for j in range(1,60)) <= eps)

print("\n" + ("ALL CHECKS PASS" if not fails else f"FAILURES: {fails}"))
sys.exit(1 if fails else 0)
