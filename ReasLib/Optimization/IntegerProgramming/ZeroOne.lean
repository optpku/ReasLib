/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Binary families and vectors

A binary family takes only the values `0` and `1`. For real vectors, the module
provides basic coordinate bounds, indicator vectors, and conversions to natural
and integer vectors. It also proves the standard product linearization for
binary factors `a` and `b`, using the bounds `a + b - 1 ≤ y`, `y ≤ a`, and
`y ≤ b` to characterize their binary product `y`.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Chapters 7 and 9.
-/

open scoped BigOperators

public section

namespace ReasLib.Optimization.IntegerProgramming

universe u v

/-- A family is `0/1`-valued when each coordinate is equal to `0` or `1`. -/
def is_zero_one_family {ι : Type u} {α : Type v} [Zero α] [One α] (x : ι → α) : Prop :=
  ∀ i, x i = 0 ∨ x i = 1

/-- Membership in `is_zero_one_family x` is exactly the coordinatewise `0/1` condition. -/
theorem is_zero_one_family_iff {ι : Type u} {α : Type v} [Zero α] [One α] {x : ι → α} :
    is_zero_one_family x ↔ ∀ i, x i = 0 ∨ x i = 1 :=
  Iff.rfl

/-- A real vector is `0/1`-valued when each coordinate is equal to `0` or `1`. -/
abbrev is_zero_one_vector {n : ℕ} (x : Fin n → ℝ) : Prop :=
  is_zero_one_family x

/-- Membership in `is_zero_one_vector x` is exactly the coordinatewise `0/1` condition. -/
theorem is_zero_one_vector_iff {n : ℕ} {x : Fin n → ℝ} :
    is_zero_one_vector x ↔ ∀ i, x i = 0 ∨ x i = 1 :=
  Iff.rfl

namespace is_zero_one_family

/-- A `0/1`-valued family takes only the values `0` and `1`. -/
theorem apply {ι : Type u} {α : Type v} [Zero α] [One α] {x : ι → α}
    (hx : is_zero_one_family x) (i : ι) :
    x i = 0 ∨ x i = 1 :=
  hx i

end is_zero_one_family

namespace is_zero_one_vector

/-- A `0/1` real vector takes only the values `0` and `1`. -/
theorem apply {n : ℕ} {x : Fin n → ℝ} (hx : is_zero_one_vector x) (i : Fin n) :
    x i = 0 ∨ x i = 1 :=
  is_zero_one_family.apply hx i

/-- Each coordinate of a `0/1` real vector is idempotent under multiplication. -/
theorem sq_eq_self {n : ℕ} {b : Fin n → ℝ} (hb : is_zero_one_vector b) (i : Fin n) :
    b i ^ 2 = b i := by
  rcases apply hb i with hbi | hbi <;> simp [hbi]

/-- Each coordinate of a `0/1` real vector is nonnegative. -/
theorem nonneg {n : ℕ} {x : Fin n → ℝ} (hx : is_zero_one_vector x) (i : Fin n) :
    0 ≤ x i := by
  rcases apply hx i with hxi | hxi
  · simp [hxi]
  · simp [hxi]

/-- Each coordinate of a `0/1` real vector is bounded above by the total coordinate sum. -/
theorem le_sum_univ {n : ℕ} {x : Fin n → ℝ} (hx : is_zero_one_vector x) (i : Fin n) :
    x i ≤ ∑ j : Fin n, x j := by
  have htail_nonneg : 0 ≤ (Finset.univ.erase i).sum x := by
    exact Finset.sum_nonneg fun j _ ↦ nonneg hx j
  calc
    x i ≤ (Finset.univ.erase i).sum x + x i := by
      exact le_add_of_nonneg_left htail_nonneg
    _ = ∑ j : Fin n, x j := by
      exact Finset.sum_erase_add (s := Finset.univ) (f := x) (Finset.mem_univ i)

end is_zero_one_vector

/-- The real indicator vector of a finite subset of `Fin n` takes only the values `0` and `1`. -/
theorem is_zero_one_vector_finsetIndicator {n : ℕ} (S : Finset (Fin n)) :
    is_zero_one_vector (fun i : Fin n ↦ if i ∈ S then (1 : ℝ) else 0) := by
  rw [is_zero_one_vector_iff]
  intro i
  by_cases hi : i ∈ S <;> simp [hi]

/-- The product of two binary real scalars is binary and satisfies the two upper bounds
and the lower bound of the standard `0,1` product linearization. -/
theorem zeroOne_mul_linearization
    {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    (a * b = 0 ∨ a * b = 1) ∧ a * b ≤ a ∧ a * b ≤ b ∧ a + b - 1 ≤ a * b := by
  -- The scalar statement is finite, so we verify the four binary cases directly.
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

/-- For binary real factors, a binary real value satisfying the two upper bounds and
the lower bound of the standard product linearization equals their product. -/
theorem eq_mul_of_zeroOne_linearization
    {a b y : ℝ}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hy : y = 0 ∨ y = 1)
    (hya : y ≤ a) (hyb : y ≤ b) (haby : a + b - 1 ≤ y) :
    y = a * b := by
  -- The inequalities leave only the unique feasible binary value in each of the four cases.
  rcases ha with rfl | rfl <;>
    rcases hb with rfl | rfl <;>
    rcases hy with rfl | rfl <;>
    nlinarith

/-- Decoding a binary real scalar by its zero test gives a natural number whose real cast
is the original scalar. -/
theorem natCast_ite_zero_one_eq_of_zeroOne
    {x : ℝ} (hx : x = 0 ∨ x = 1) :
    (((if x = 0 then 0 else 1 : ℕ) : ℝ) = x) := by
  -- The reconstructed entry is exactly the unique binary value already carried by `x`.
  rcases hx with rfl | rfl <;> norm_num

/-- A binary real vector is the coordinatewise real cast of a natural vector whose
coordinates are at most one. -/
theorem exists_natCast_eq_of_binaryCoords {n : ℕ} {x : Fin n → ℝ}
    (hbin : ∀ i, x i = 0 ∨ x i = 1) :
    ∃ y : Fin n → ℕ, (∀ i, y i ≤ 1) ∧ x = fun i ↦ (y i : ℝ) := by
  classical
  refine ⟨fun i ↦ if x i = 0 then 0 else 1, ?_, ?_⟩
  · intro i
    by_cases hi : x i = 0 <;> simp [hi]
  · funext i
    exact (natCast_ite_zero_one_eq_of_zeroOne (hbin i)).symm

/-- A real `0/1` vector can be recast as an integer `0/1` vector
without changing its real coordinates. -/
lemma exists_intCast_eq_of_binaryCoords
    {n : ℕ}
    (z : Fin n → ℝ)
    (hz : ∀ i, z i = 0 ∨ z i = 1) :
    ∃ w : Fin n → ℤ, ∀ i, (w i : ℝ) = z i := by
  obtain ⟨y, _, hy⟩ := exists_natCast_eq_of_binaryCoords hz
  refine ⟨fun i ↦ (y i : ℤ), fun i ↦ ?_⟩
  simpa only [Int.cast_natCast] using (congrFun hy i).symm

/-- An integer whose real cast lies in `[0,1]` is either `0` or `1`. -/
lemma int_eq_zero_or_one_of_cast_mem_unit
    (z : ℤ)
    (hz_nonneg : 0 ≤ (z : ℝ))
    (hz_le_one : (z : ℝ) ≤ 1) :
    z = 0 ∨ z = 1 := by
  -- Move the interval bounds back to `ℤ` and close the two-point interval arithmetically.
  have hz_nonneg' : 0 ≤ z := by
    exact_mod_cast hz_nonneg
  have hz_le_one' : z ≤ 1 := by
    exact_mod_cast hz_le_one
  omega

end ReasLib.Optimization.IntegerProgramming

end
