/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.NormNum

/-!
# Integer determinants and reduction modulo two

Every principal submatrix of `2 • A - 1` reduces to the negative identity
over `ZMod 2`. A finite square integer matrix with that reduction has odd
determinant, and in particular its determinant is nonzero. The nonvanishing
lemma uses the fact that reduction commutes with taking determinants.
-/

public section

namespace Matrix

/-- Reducing twice an integer minus another integer modulo `2` gives the negative of
the second integer's residue. -/
private lemma intCast_two_mul_sub_eq_neg (x y : ℤ) :
    ((2 * x - y : ℤ) : ZMod 2) = -(y : ZMod 2) := by
  -- Push the integer arithmetic into `ZMod 2`, where the coefficient `2` vanishes.
  push_cast
  simp only [CharTwo.two_eq_zero, zero_mul, zero_sub]

/-- Restricting twice an integer matrix minus the identity along the same embedding
on both coordinates gives the negative identity after reduction modulo two. -/
theorem submatrix_map_modTwo_two_smul_sub_one {m n : Type*} [DecidableEq m] [DecidableEq n]
    (A : Matrix m m ℤ) (e : n ↪ m) :
    (((2 : ℤ) • A - 1).submatrix e e).map (Int.castRingHom (ZMod 2)) =
      -(1 : Matrix n n (ZMod 2)) := by
  ext a b
  simp only [Matrix.submatrix_apply, Matrix.map_apply, Matrix.neg_apply, Matrix.sub_apply,
    Matrix.smul_apply, Int.zsmul_eq_mul, Matrix.one_apply]
  by_cases hab : a = b
  · subst b
    simp only [ite_true]
    exact intCast_two_mul_sub_eq_neg _ _
  · have hne : e a ≠ e b := fun h ↦ hab (e.injective h)
    rw [ite_eq_right hne, ite_eq_right hab]
    exact intCast_two_mul_sub_eq_neg _ _

/-- A finite square integer matrix that reduces to the negative identity modulo two has
nonzero determinant. -/
theorem det_ne_zero_of_map_modTwo_eq_neg_one {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ)
    (hmap : A.map (Int.castRingHom (ZMod 2)) = -(1 : Matrix n n (ZMod 2))) :
    A.det ≠ 0 := by
  intro h
  have hunit : IsUnit (RingHom.mapMatrix (Int.castRingHom (ZMod 2)) A).det := by
    rw [RingHom.mapMatrix_apply, hmap]
    exact (Matrix.isUnit_iff_isUnit_det _).mp
      (IsUnit.neg (isUnit_one : IsUnit (1 : Matrix n n (ZMod 2))))
  rw [← RingHom.map_det (Int.castRingHom (ZMod 2)) A, h, map_zero] at hunit
  exact IsUnit.ne_zero hunit rfl

end Matrix
