/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

/-!
# Homogeneous Horner evaluation

For `n + 1` coefficients in ascending order, `Polynomial.homogeneousHorner`
computes the sum of `p_k * u^k * s^(n-k)` over a commutative ring. The fold
tracks the current power of `s` alongside the running value, so it uses a
linear number of ring operations and requires no division.

The evaluation lemmas give the update for a prepended coefficient and the
finite-sum formula for a tabulated coefficient list, including the empty list.
-/

@[expose] public section

namespace Polynomial

open scoped BigOperators

/-- Homogeneous Horner evaluation retains the current denominator power in a
second state component. The fold uses a linear number of ring operations. -/
def homogeneousHornerState {R : Type*} [CommRing R] (u s : R) (p : List R) : R × R :=
  p.foldr (fun a r ↦ (a * r.2 + u * r.1, s * r.2)) (0, 1)

/-- Evaluate an ascending coefficient list at homogeneous coordinates `u` and `s` by
projecting the first component of the Horner state. -/
def homogeneousHorner {R : Type*} [CommRing R] (u s : R) (p : List R) : R :=
  (homogeneousHornerState u s p).1

/-- The empty coefficient list has state consisting of zero and unit scale power. -/
@[simp] theorem homogeneousHornerState_nil {R : Type*} [CommRing R] (u s : R) :
    homogeneousHornerState u s [] = (0, 1) := rfl

/-- Homogeneous Horner evaluation of the empty coefficient list is zero. -/
@[simp] theorem homogeneousHorner_nil {R : Type*} [CommRing R] (u s : R) :
    homogeneousHorner u s [] = 0 := rfl

/-- The second component of the homogeneous Horner state is `s` raised to the list length. -/
theorem homogeneousHornerState_snd {R : Type*} [CommRing R] (u s : R) (p : List R) :
    (homogeneousHornerState u s p).2 = s ^ p.length := by
  induction p with
  | nil => simp
  | cons a p ih =>
    change s * (homogeneousHornerState u s p).2 = s ^ (p.length + 1)
    rw [ih, pow_succ]
    ring

/-- Prepending `a` adds its scaled contribution `a * s ^ p.length` to `u` times the tail value. -/
theorem homogeneousHorner_cons {R : Type*} [CommRing R]
    (u s a : R) (p : List R) :
    homogeneousHorner u s (a :: p) =
      a * s ^ p.length + u * homogeneousHorner u s p := by
  change a * (homogeneousHornerState u s p).2 + u * homogeneousHorner u s p = _
  rw [homogeneousHornerState_snd]

/-- Exact finite-sum semantics, including an empty coefficient vector. -/
theorem homogeneousHorner_ofFn {R : Type*} [CommRing R] (u s : R)
    (N : ℕ) (p : Fin N → R) :
    homogeneousHorner u s (List.ofFn p) =
      ∑ k : Fin N, p k * u ^ k.val * s ^ (N - 1 - k.val) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.ofFn_succ, homogeneousHorner_cons, List.length_ofFn, ih]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Nat.add_sub_cancel_right,
      Nat.sub_zero, Fin.val_succ]
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    have hexp : N - (k.val + 1) = N - 1 - k.val := by omega
    rw [hexp, pow_succ]
    ring

/-- For `n + 1` ascending coefficients, the term at index `k` has powers
`u ^ k.val` and `s ^ (n - k.val)` in the homogeneous evaluation. -/
theorem homogeneousHorner_ofFn_degree {R : Type*} [CommRing R] (u s : R)
    (n : ℕ) (p : Fin (n + 1) → R) :
    homogeneousHorner u s (List.ofFn p) =
      ∑ k : Fin (n + 1), p k * u ^ k.val * s ^ (n - k.val) := by
  simpa only [Nat.add_sub_cancel_right] using homogeneousHorner_ofFn u s (n + 1) p

end Polynomial
