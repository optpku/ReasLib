/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Finite bilinear expansions

An entrywise pairing can be evaluated before or after forming two finite
linear combinations. The antisymmetric case gives the polarized Lagrange
identity and an expansion using two-by-two minors.
-/

public section

namespace Fintype

open Finset

variable {I J P Q R : Type*} [Fintype I] [Fintype J] [Fintype P] [Fintype Q]

section Semiring

variable [CommSemiring R]

/-- Pair two linear combinations coordinatewise with prescribed weights. -/
theorem sum_mul_sum_weighted (a : I → R) (b : J → R) (x : I → P → R)
    (y : J → P → R) (c : P → R) :
    ∑ i, ∑ j, a i * b j * (∑ p, x i p * y j p * c p) =
      ∑ p, (∑ i, a i * x i p) * (∑ j, b j * y j p) * c p := by
  simp only [Fintype.sum_mul_sum]
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [← sum_prod_type', Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- A bilinear form in coordinates evaluated on two finite linear combinations. -/
theorem sum_mul_sum_bilinear (a : I → R) (b : J → R) (x : I → P → R)
    (y : J → Q → R) (B : P → Q → R) :
    ∑ i, ∑ j, a i * b j * (∑ p, ∑ q, x i p * y j q * B p q) =
      ∑ p, ∑ q, (∑ i, a i * x i p) * (∑ j, b j * y j q) * B p q := by
  simpa only [sum_prod_type] using sum_mul_sum_weighted a b
    (fun i (r : P × Q) => x i r.1) (fun j r => y j r.2) (fun r => B r.1 r.2)

theorem sum_mul_sum_sq (a : I → R) (x : I → P → R) :
    ∑ i, ∑ j, a i * a j * (∑ p, x i p * x j p) =
      ∑ p, (∑ i, a i * x i p) ^ 2 := by
  simpa only [mul_one, sq] using sum_mul_sum_weighted a a x x (fun _ => 1)

end Semiring

variable [CommRing R]

/-- Polarized Lagrange identity over a commutative ring, without division by two. -/
theorem two_mul_sum_mul_sum_sub (x y z w : P → R) :
    2 * ((∑ p, x p * z p) * (∑ q, y q * w q) -
      (∑ p, x p * w p) * (∑ q, y q * z q)) =
      ∑ p, ∑ q, (x p * y q - x q * y p) * (z p * w q - z q * w p) := by
  simp only [two_mul, Fintype.sum_mul_sum, ← Finset.sum_sub_distrib]
  conv_lhs => rhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

/-- Squared norm of the skew part of a weighted sum of rank-one matrices. -/
theorem two_mul_sum_mul_gram_sub (a : I → R) (x y : I → P → R) :
    2 * (∑ i, ∑ j, a i * a j *
      ((∑ p, x i p * x j p) * (∑ q, y i q * y j q) -
        (∑ p, x i p * y j p) * (∑ q, y i q * x j q))) =
      ∑ p, ∑ q, (∑ i, a i * (x i p * y i q - x i q * y i p)) ^ 2 := by
  have h (u v s t : P → R) (r : R) :
      2 * (r * ((∑ p, u p * s p) * (∑ q, v q * t q) -
        (∑ p, u p * t p) * (∑ q, v q * s q))) =
      r * (∑ p, ∑ q, (u p * v q - u q * v p) * (s p * t q - s q * t p)) := by
    rw [mul_left_comm, two_mul_sum_mul_sum_sub]
  simp_rw [Finset.mul_sum _ _ (2 : R), h]
  simpa only [sum_prod_type] using sum_mul_sum_sq a
    (fun i (r : P × P) => x i r.1 * y i r.2 - x i r.2 * y i r.1)

end Fintype
