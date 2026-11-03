/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Forget
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Category
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FinitePresentation.BaseChange
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.CatCommSqOver
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Resize

/-!
# Base change of coherent sheaves along a morphism of bases

For `g : B' ⟶ B` of algebraic spaces, the pasting isomorphism
`(X ×_B B') ×_{B'} T ≅ X ×_B T` transports finitely presented flat modules
with proper support, yielding a functor `Obj (pullback.snd f g) ⥤ Obj f`.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.CohStack
open CategoryTheory.Limits CategoricalPullback

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.CohStack

variable {S : Scheme.{u}} {X B B' : AlgebraicSpace S}

/-- The canonical identification `(X ×_B B') ×_{B'} T ≅ X ×_B T`. -/
@[expose]
def fiberIso (f : X ⟶ B) (g : B' ⟶ B) (σ : SchemesOver B') :
    fiber (pullback.snd f g) σ ≅ fiber f ((CostructuredArrow.map g).obj σ) :=
  pullbackLeftPullbackSndIso f g σ.hom

/-- The first projection of `fiberIso.hom` is the composite of the projections to `X`. -/
@[expose]
def fiberIso_fst (f : X ⟶ B) (g : B' ⟶ B) (σ : SchemesOver B') :
    (fiberIso f g σ).hom ≫ pullback.fst f ((CostructuredArrow.map g).obj σ).hom =
      pullback.fst (pullback.snd f g) σ.hom ≫ pullback.fst f g :=
  pullbackLeftPullbackSndIso_hom_fst f g σ.hom

/-- The second projection of `fiberIso.hom` recovers the projection to `T`. -/
@[expose]
def fiberIso_snd (f : X ⟶ B) (g : B' ⟶ B) (σ : SchemesOver B') :
    (fiberIso f g σ).hom ≫ pullback.snd f ((CostructuredArrow.map g).obj σ).hom =
      pullback.snd (pullback.snd f g) σ.hom :=
  pullbackLeftPullbackSndIso_hom_snd f g σ.hom

end AlgebraicGeometry.AlgebraicSpace.CohStack
