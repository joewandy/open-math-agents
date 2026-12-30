"""Supply intermediate Lucas-Lehmer residues to bound kernel reduction depth."""

import sys

sys.set_int_max_str_digits(0)
print("""import Mathlib.NumberTheory.LucasLehmer

namespace Gap287.G29
open LucasLehmer.norm_num_ext
set_option maxRecDepth 160000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000
""")
for n in [19937, 21701, 23209]:
    print(f"""theorem p{n} : Nat.Prime (2^{n} - 1) := by
  apply lucas_lehmer_sufficiency {n} (by decide)
  exact testTrueHelper _ (by decide) (by decide +kernel)
""")
print("""theorem appendResidues (b q i j : ℕ) :
    sModNatAux b q (i+j) = sModNatAux (sModNatAux b q i) q j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ, sModNatAux, ih, sModNatAux]

def q44 : ℕ := 2^44497 - 1
def v0 : ℕ := 4 % q44""")
n = 44497
q = 2**n - 1
v = 4
names = []
steps = [7500] * 5 + [n - 2 - 37500]
for i, k in enumerate(steps):
    for _ in range(k):
        x = v * v - 2
        v = (x & q) + (x >> n)
        if v >= q:
            v -= q
        if v < 0:
            v += q
    print(f"def v{i + 1} : ℕ := {v}")
    name = f"res{i + 1}"
    names.append(name)
    print(f"theorem {name} : sModNatAux v{i} q44 {k} = v{i + 1} := by decide +kernel")
assert v == 0
print("""
theorem p44497 : Nat.Prime (2^44497 - 1) := by
  apply lucas_lehmer_sufficiency 44497 (by decide)
  apply testTrueHelper _ (by decide)
  rw [sModNatTR_eq_sModNat, ← sModNatAux_eq]
  change sModNatAux v0 q44 44495 = 0""")
for i, k in enumerate(steps[:-1]):
    print(
        f"  rw [show {sum(steps[i:])} = {k}+{sum(steps[i + 1 :])} by decide, appendResidues, res{i + 1}]"
    )
print(f"  exact res{len(steps)}\n")
for n in ["p19937", "p21701", "p23209", "appendResidues", *names, "p44497"]:
    print("#print axioms", n)
print("end Gap287.G29")
