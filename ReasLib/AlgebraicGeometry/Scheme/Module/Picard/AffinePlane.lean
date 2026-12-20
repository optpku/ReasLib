/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.MvPolynomial.Rename
public import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.CategoryTheory.Monoidal.Picard
public import ReasLib.AlgebraicGeometry.Scheme.Variety.AffinePresentation

/-!
# Invertible sheaves on the affine plane
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory
open CategoryTheory.MonoidalCategory
open MvPolynomial
open Scheme.Modules

noncomputable section

universe u

namespace AlgebraicGeometry

/-- Two-dimensional affine space over `k` is isomorphic to `Spec (k[x, y])`. -/
def affineSpaceTwo_specIso (k : Type u) [Field k] :
    AffineSpaceOverField k 2 ≅ Spec (CommRingCat.of (MvPolynomial (Fin 2) k)) :=
  AffineSpace.SpecIso (ULift.{u} (Fin 2)) (CommRingCat.of k) ≪≫
    (Scheme.Spec.mapIso
        (renameEquiv k (Equiv.ulift.{u} : ULift.{u} (Fin 2) ≃ Fin 2)).toRingEquiv.toCommRingCatIso.op).symm

end AlgebraicGeometry
