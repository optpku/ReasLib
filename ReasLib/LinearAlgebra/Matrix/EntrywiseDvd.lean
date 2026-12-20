/-
Copyright (c) 2026 Zichen Wang, Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, MatDecompFormal, Zichen Wang, Wanli Ma
Source: https://github.com/wl-ma/MatDecompFormal
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Matrix.Mul

/-!
# Entrywise divisibility under matrix multiplication

A common divisor of the entries of a matrix over a commutative semiring
also divides the entries after multiplication on either side.
-/

public section

universe u v

namespace Matrix

variable {R : Type v} {m n : Type u} [CommSemiring R]

/-- A common divisor of the entries of `A` divides every entry of `P * A`. -/
lemma dvd_mul_left_of_dvd_entries
    [Fintype m] [Fintype n] {p : Type u} [Fintype p]
    (a : R) (P : Matrix p m R) {A : Matrix m n R}
    (hA : ∀ i j, a ∣ A i j) :
    ∀ i j, a ∣ (P * A) i j := by
  intro i j
  classical
  rw [Matrix.mul_apply]
  apply Finset.dvd_sum
  intro k _hk
  rcases hA k j with ⟨c, hc⟩
  refine ⟨P i k * c, ?_⟩
  rw [hc]
  ac_rfl

/-- A common divisor of the entries of `A` divides every entry of `A * Q`. -/
lemma dvd_mul_right_of_dvd_entries
    [Fintype m] [Fintype n] {p : Type u} [Fintype p]
    (a : R) {A : Matrix m n R} (Q : Matrix n p R)
    (hA : ∀ i j, a ∣ A i j) :
    ∀ i j, a ∣ (A * Q) i j := by
  intro i j
  classical
  rw [Matrix.mul_apply]
  apply Finset.dvd_sum
  intro k _hk
  rcases hA i k with ⟨c, hc⟩
  refine ⟨c * Q k j, ?_⟩
  rw [hc]
  ac_rfl

end Matrix
