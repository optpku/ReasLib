/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Int.NatAbs
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Binary encoding sizes of rational data

An integer uses the binary length of its absolute value plus one sign
bit. A rational number also includes the binary length of its positive
denominator. The encoding sizes of finite vectors and rational matrices
are sums over their entries. For a rational linear system, the total is
the size of its coefficient matrix plus the size of its right-hand side.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*, Chapter 1.
-/

@[expose] public section

/-- The binary size of a product is at most the sum of the sizes of its factors. -/
lemma Nat.size_mul_le (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  -- Compare the product with the product of the defining power-of-two bounds.
  refine Nat.size_le.2 ?_
  calc
    a * b < 2 ^ Nat.size a * 2 ^ Nat.size b :=
      Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self a) (Nat.lt_size_self b)
    _ = 2 ^ (Nat.size a + Nat.size b) := by rw [pow_add]

namespace EncodingSize

/-- The encoding size of an integer `z` is `Nat.size z.natAbs + 1`, i.e. the
binary length of `|z|` together with one sign bit. -/
def integer (z : ℤ) : ℕ :=
  Nat.size z.natAbs + 1

/-- The defining equation for `EncodingSize.integer`. -/
@[simp] theorem integer_eq (z : ℤ) :
    integer z = Nat.size z.natAbs + 1 :=
  by simp [integer]

/-- The encoding size of a rational number `q` is the sum of one sign bit,
the binary length of `q.num.natAbs`, and the binary length of the positive denominator `q.den`. -/
def rational (q : ℚ) : ℕ :=
  Nat.size q.num.natAbs + Nat.size q.den + 1

/-- The defining equation for `EncodingSize.rational`. -/
@[simp] theorem rational_eq (q : ℚ) :
    rational q = Nat.size q.num.natAbs + Nat.size q.den + 1 :=
  by simp [rational]

/-- The entrywise sum of integer encoding sizes on a finite integer vector. -/
def integerVector {n : ℕ} (v : Fin n → ℤ) : ℕ :=
  ∑ i : Fin n, integer (v i)

/-- The defining sum formula for `EncodingSize.integerVector`. -/
@[simp] theorem integerVector_eq_sum {n : ℕ} (v : Fin n → ℤ) :
    integerVector v = ∑ i : Fin n, integer (v i) :=
  by simp [integerVector]

/-- The encoding size of a rational vector is the sum of the encoding sizes
of its entries. -/
def rationalVector {n : ℕ} (v : Fin n → ℚ) : ℕ :=
  ∑ i : Fin n, rational (v i)

/-- The defining sum formula for `EncodingSize.rationalVector`. -/
@[simp] theorem rationalVector_eq_sum {n : ℕ} (v : Fin n → ℚ) :
    rationalVector v = ∑ i : Fin n, rational (v i) :=
  by simp [rationalVector]

/-- The encoding size of a rational matrix is the sum of the encoding sizes
of its entries. -/
def rationalMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : ℕ :=
  ∑ i : Fin m, rationalVector (A i)

/-- The defining row-wise sum formula for `EncodingSize.rationalMatrix`. -/
@[simp] theorem rationalMatrix_eq_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    rationalMatrix A = ∑ i : Fin m, rationalVector (A i) :=
  by simp [rationalMatrix]

/-- Expanding `EncodingSize.rationalMatrix` all the way gives the sum of the encoding sizes of
its individual entries. -/
theorem rationalMatrix_eq_sum_entries {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    rationalMatrix A = ∑ i : Fin m, ∑ j : Fin n, rational (A i j) := by
  simp [rationalMatrix, rationalVector]

/-- The encoding size of a rational linear system is the sum of the coefficient-matrix encoding and the right-hand-side vector encoding. -/
def rationalLinearSystemEncodingSize {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) : ℕ :=
  rationalMatrix A + rationalVector b

end EncodingSize
