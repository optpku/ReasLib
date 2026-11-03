/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.CategoryTheory.MorphismProperty.Representable.MonoDiagonal
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Atlas.Input
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IdealSubobject
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IdealSheaf

/-!
# Closed subspaces cut out by ideal sheaves

A quasi-coherent ideal sheaf `I ⊂ 𝒪_X` cuts out a closed subspace of an
algebraic space `X`. Scheme-theoretic intersection and union of closed
subspaces are the closed subspaces cut out by `I ⊔ J` and `I ⊓ J`.
-/

@[expose]
public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S}

/-- The morphism `ofOver T.unop ⟶ X` determined by a `T`-point of `X`. -/
def homOfPoint {T : (Over S)ᵒᵖ} (h : X.functorOfPoints.obj T) :
    ofOver T.unop ⟶ X :=
  yonedaEquiv.symm h

/-- `homOfPoint` is the Yoneda inverse of a `T`-point. -/
theorem homOfPoint_eq {T : (Over S)ᵒᵖ} (h : X.functorOfPoints.obj T) :
    homOfPoint h = yonedaEquiv.symm h :=
  rfl

namespace SubschemeAtlas

/-- An affine open of the original scheme atlas, over the original base. -/
def affineOver (X : AlgebraicSpace S) (U : (AtlasInput.scheme X).left.affineOpens) :
    Over S :=
  Over.mk (U.1.ι ≫ (AtlasInput.scheme X).hom)

/-- The affine open maps to `X` through the atlas supplied by the input. -/
def affineMap (X : AlgebraicSpace S) (U : (AtlasInput.scheme X).left.affineOpens) :
    ofOver (affineOver X U) ⟶ X :=
  yoneda.map (Over.homMk U.1.ι rfl : affineOver X U ⟶ AtlasInput.scheme X) ≫
    AtlasInput.map X

end SubschemeAtlas

namespace ClosedSubspace

end ClosedSubspace

namespace Hom

end Hom

namespace ClosedSubspace

end ClosedSubspace

end AlgebraicGeometry.AlgebraicSpace
