"""Generate literal certificates. Lean reconstructs the claims with kernel computation."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import caps as C

print("""import Complement
import FinitePower

namespace Gap287.G29
open G23 G23.RenewRow
set_option exponentiation.threshold 100000
set_option maxRecDepth 170000
set_option maxHeartbeats 0
""")
print(f"def d : ℕ := 1 + {(C.d - 1) >> 17000} * 2^17000")
print("""def p : ℕ := (6170*d+1)/6171
def r : ℕ := (10621*d-1)/10620
def s : ℕ := (11186*r+1)/11187
""")
names = []
for i, k in enumerate([14560, 14556]):
    for key, n in zip("DEPW", C.data(k)):
        print(f"def {key}{i} : ℕ := {n}")
    print(f"""
theorem capD{i} : Cap {k} D{i} :=
  ⟨by decide +kernel, check_sound (by decide +kernel)⟩
theorem capE{i} : Cap ({k}/2) E{i} :=
  ⟨by decide +kernel, check_sound (by decide +kernel)⟩
theorem total{i} : G24.whole D{i} {k} = W{i} := by decide +kernel
""")
    names.extend([f"capD{i}", f"capE{i}", f"total{i}"])
for x, b in zip("pdrs", [331, 347, 59, 113]):
    i = int(x == "s")
    k = [14560, 14556][i]
    u, v = C.cert(getattr(C, x), k)
    print(f"""
theorem prime_{x} : {x}.Prime :=
  FinitePower.prime (e := 17000) (a := {b}) (by decide +kernel)

theorem block_{x} {{M z : ℕ}} (hM : M < {k + 1}*{x}) (hit : {x} ∣ z) : Omitted M z := by
  apply G24.omitted (P := P{i}) (u := {u}) (v := {v}) capD{i} capE{i}
    (by decide +kernel) total{i} (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) prime_{x}
    (g := 1) (by decide)
  · simpa using hM
  · simpa using hit
""")
    names.extend(["prime_" + x, "block_" + x])
for n in names:
    print("#print axioms", n)
print("end Gap287.G29")
