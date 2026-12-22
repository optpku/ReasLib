/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Sites.LocallyInjective
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.Presheaf.Reduction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Reduced.Immersion
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Reduction.Affine
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Spaces
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic

/-!
# Structure sheaves on the small étale site of a formal algebraic space

On an affine étale morphism `φ : U ⟶ X`, the value of a structure sheaf at
`U_red` is the inverse-limit ring of stage global sections of any directed
affine thickening presentation of `U`. Here `U_red` is the representing affine
scheme of `U ×_X X_red`, the object of the reduction-pullback affine étale comparison.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MorphismProperty CategoryTheory.ObjectProperty
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

variable {S : Scheme.{u}}

/-- Inverse-limit diagram of stage global-section rings: the value at `i` is
`Γ((D.obj i).left, ⊤)`, and the transition maps are `appTop` (contravariant in
`D.map`). -/
def stageGlobalSectionsFunctor {Λ : Type u} [Preorder Λ] (D : Λ ⥤ Over S) :
    Λᵒᵖ ⥤ RingCat.{u} :=
  D.op ⋙ (Over.forget S).op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat

/-- Inverse-limit ring of stage global sections of a diagram of schemes over
`S`, as a limit in `RingCat`. -/
def stageLimitRing {Λ : Type u} [Preorder Λ] (D : Λ ⥤ Over S) : RingCat.{u} :=
  limit (stageGlobalSectionsFunctor D)

/-- Projection from the inverse-limit ring of stage global sections onto the
stage `i` ring. -/
def stageLimitRing_π {Λ : Type u} [Preorder Λ] (D : Λ ⥤ Over S) (i : Λ) :
    stageLimitRing D ⟶ (stageGlobalSectionsFunctor D).obj (op i) :=
  limit.π (stageGlobalSectionsFunctor D) (op i)

/-- A colimit presentation of `X` by a diagram `D` of schemes over `S` is a
cocone on the Yoneda embedding of `D` together with a comparison morphism to
`X` that is an fppf-local isomorphism. -/
structure ColimitPresentation {S : Scheme.{u}} {Λ : Type u} [Preorder Λ]
    (D : Λ ⥤ Over S) (X : (Over S)ᵒᵖ ⥤ Type u) where
  /-- The cocone on `D ⋙ yoneda`. -/
  c : Cocone (D ⋙ yoneda)
  /-- The comparison morphism from the cocone point to `X`. -/
  η : c.pt ⟶ X
  /-- The cocone is a colimit. -/
  isColimit : IsColimit c
  /-- The comparison is fppf-locally surjective. -/
  locallySurjective : Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) η
  /-- The comparison is fppf-locally injective. -/
  locallyInjective : Presheaf.IsLocallyInjective (Scheme.fppfTopology.over S) η

/-- Package a Yoneda-cocone comparison that is an fppf-local isomorphism as a
colimit presentation. -/
def ColimitPresentation.ofCocone {Λ : Type u} [Preorder Λ]
    {D : Λ ⥤ Over S} {X : (Over S)ᵒᵖ ⥤ Type u}
    (c : Cocone (D ⋙ yoneda)) (η : c.pt ⟶ X) (isColimit : IsColimit c)
    (locallySurjective :
      Presheaf.IsLocallySurjective (Scheme.fppfTopology.over S) η)
    (locallyInjective :
      Presheaf.IsLocallyInjective (Scheme.fppfTopology.over S) η) :
    ColimitPresentation D X where
  c := c
  η := η
  isColimit := isColimit
  locallySurjective := locallySurjective
  locallyInjective := locallyInjective

end AlgebraicGeometry.FormalAlgebraicSpace

