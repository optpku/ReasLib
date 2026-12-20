/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.Reindex
public import ReasLib.AlgebraicGeometry.GeneralLinear.GroupScheme
public import ReasLib.AlgebraicGeometry.GeneralLinear.Two
public import ReasLib.AlgebraicGeometry.GroupScheme.Subgroup.Factorization
public import ReasLib.RingTheory.Sequence.Koszul.Regularity.UpperTriangular

/-!
# The upper-triangular subgroup of `GL₂`

This file constructs the upper-triangular subgroup scheme of `GL₂`, its group structure, and
its closed inclusion.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped AlgebraicGeometry CategoryTheory.MonObj

noncomputable section

universe u

namespace AlgebraicGeometry.GLTwo.UpperTriangular

/-- The coordinate ring of the rank-two upper-triangular group scheme. -/
abbrev coordinateRing (k : Type u) [CommRing k] : Type u :=
  RingTheory.Sequence.UpperTriangular.Ring k 2

/-- The universal upper-triangular matrix, reindexed by `GLTwo.index`. -/
def rawUniversalMatrix (k : Type u) [CommRing k] :
  Matrix (GLTwo.index) (GLTwo.index) (coordinateRing k) :=
  Matrix.reindex (Equiv.ulift : ULift.{u} (Fin 2) ≃ Fin 2).symm
      (Equiv.ulift : ULift.{u} (Fin 2) ≃ Fin 2).symm
    (RingTheory.Sequence.UpperTriangular.matrix :
      Matrix (Fin 2) (Fin 2) (coordinateRing k))

/-- The upper-triangular scheme over `Spec(k)`. -/
abbrev schemeOver (k : Type u) [CommRing k] : Over (Spec (CommRingCat.of k)) :=
  Scheme.OverSpec.affine (CommRingCat.ofHom (algebraMap k (coordinateRing k)))

/-- Polynomial evaluation at an upper-triangular invertible matrix. -/
def polynomialEval {A : Type u} [CommRing A] (k : Type u) [CommRing k]
    (φ : k →+* A) (M : Matrix.GeneralLinearGroup (GLTwo.index) A) :
    MvPolynomial (RingTheory.Sequence.UpperTriangular.Index 2) k →+* A :=
  MvPolynomial.eval₂Hom φ fun ij ↦ M (ULift.up ij.1.1) (ULift.up ij.1.2)

end AlgebraicGeometry.GLTwo.UpperTriangular
