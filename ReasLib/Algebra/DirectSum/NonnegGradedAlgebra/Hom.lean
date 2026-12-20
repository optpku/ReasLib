/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Category.Basic
public import ReasLib.Algebra.DirectSum.NonnegGradedAlgebra

/-!
# Morphisms of nonnegatively graded algebras

This file owns degree-preserving morphisms of bundled nonnegatively graded algebras, their
degreewise evaluation API, and the resulting category.  It is independent of divided powers.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped DirectSum

universe u v

namespace NonnegGradedAlgebra

variable {R : Type u} [CommRing R]
variable {A B C D : NonnegGradedAlgebra.{u, v} R}

/-- A degree-preserving homomorphism of nonnegatively graded `R`-algebras. -/
structure Hom (A B : NonnegGradedAlgebra.{u, v} R) where
  /-- The linear map on each homogeneous piece. -/
  map (n : ℕ) : A.piece n →ₗ[R] B.piece n
  /-- The graded unit is preserved. -/
  map_one : map 0 GradedMonoid.GOne.one = GradedMonoid.GOne.one
  /-- Homogeneous multiplication is preserved. -/
  map_mul (n m : ℕ) (x : A.piece n) (y : A.piece m) :
    map (n + m) (GradedMonoid.GMul.mul x y) =
      GradedMonoid.GMul.mul (map n x) (map m y)

namespace Hom

/-- A graded-algebra homomorphism acts degreewise on homogeneous elements. -/
instance : CoeFun (Hom A B) (fun _ ↦ ∀ n : ℕ, A.piece n → B.piece n) where
  coe f n := f.map n

/-- The induced linear map on the direct sum of even pieces. -/
def evenMap (f : Hom A B) : A.evenPart →ₗ[R] B.evenPart :=
  DirectSum.toModule R ℕ B.evenPart fun d ↦ (B.evenHom d).comp (f.map (2 * d))

/-- The induced linear map on the direct sum of positive even pieces. -/
def evenPositiveMap (f : Hom A B) : A.evenPositivePart →ₗ[R] B.evenPositivePart :=
  DirectSum.toModule R ℕ B.evenPositivePart fun d ↦
    (B.evenPositiveHom d).comp (f.map (2 * (d + 1)))

end Hom

end NonnegGradedAlgebra

