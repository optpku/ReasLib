/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.AffineFamily
public import ReasLib.AlgebraicGeometry.Scheme.Sites.AffineOver

/-!
# Finite affine families in affine scheme slices

This leaf turns a finite affine family over the source of an affine object of
`Over S` into explicit objects, arrows, and a presieve in `S.AffineOver`.
It is independent of a topology and is shared by standard-cover
presentations.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AffineOver

/-- The `j`-th chart of an affine family over the source of `U`, regarded as
an affine object over the original base scheme. -/
def ofAffineFamilyObj {S : Scheme.{u}} (U : S.AffineOver)
    (family : AffineFamilyOver U.obj.left) (j : Fin family.n) : S.AffineOver :=
  AffineOver.mk _ (family.isAffine j) (family.map j ≫ U.obj.hom)

/-- The arrow from a chart of an affine family to its affine-slice target. -/
def ofAffineFamilyMap {S : Scheme.{u}} (U : S.AffineOver)
    (family : AffineFamilyOver U.obj.left) (j : Fin family.n) :
    ofAffineFamilyObj U family j ⟶ U :=
  AffineOver.homMk (family.map j) rfl

/-- The presieve on `U` represented by an affine family over the source of
`U`. -/
def ofAffineFamilyPresieve {S : Scheme.{u}} (U : S.AffineOver)
    (family : AffineFamilyOver U.obj.left) : Presieve U :=
  Presieve.ofArrows (ofAffineFamilyObj U family) (ofAffineFamilyMap U family)

end AlgebraicGeometry.Scheme.AffineOver
