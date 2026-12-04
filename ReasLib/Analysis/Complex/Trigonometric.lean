/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
-/

module

public import Mathlib.Analysis.Complex.Trigonometric

/-!
# Integer powers in complex trigonometry

De Moivre's formula holds for complex arguments and every integer power.
Writing `cos z + sin z * I` as `exp (z * I)` reduces the identity
to the exponential law for integer multiples, including negative powers.
-/

@[expose] public section

namespace Complex

/-- The integer power of cos z + i sin z is cos (nz) + i sin (nz). -/
theorem cos_add_sin_mul_I_zpow (n : ℤ) (z : ℂ) :
    (cos z + sin z * I) ^ n = cos ((n : ℂ) * z) + sin ((n : ℂ) * z) * I := by
  rw [← exp_mul_I, ← exp_mul_I, ← exp_int_mul, mul_assoc]

end Complex
