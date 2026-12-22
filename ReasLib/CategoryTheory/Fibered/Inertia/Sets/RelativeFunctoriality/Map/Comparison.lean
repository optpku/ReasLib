/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Lift.Construction
public import ReasLib.CategoryTheory.Fibered.InSets.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.InSets.Hom.Equivalence
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Slice
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.FullSubbicategory
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Cospan.Basic.Core
public import ReasLib.CategoryTheory.Fibered.Cleavage.Basic.Intrinsic
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Map.Comparison
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Map.CospanTransform
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Map.Projection
public import ReasLib.CategoryTheory.Limits.CategoricalPullback.Map.TwoCell
public import ReasLib.CategoryTheory.Bicategory.FullSubbicategory.Pseudofunctor.Construction
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Map.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Cospan.Basic.Modification
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Precomposition
public import
  ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Precomposition.Pseudofunctor.Basic
public import
  ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.PointwiseEquivalence.Components
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Map.Construction
public import
  ReasLib.CategoryTheory.Fibered.Inertia.DiagonalComparison.Comparison.Construction.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Set-fibred relative inertia square comparison

The normalized total-functor isomorphism associated to an invertibly commuting square,
together with its component readouts.
-/
@[expose] public section
universe u v vS w
namespace CategoryTheory
open BasedCategory BasedFunctor
open scoped Bicategory
namespace FiberedCategoryOver.Sets.RelativeInertia
variable {C : Type u} [Category.{v} C]
/-- The total-functor comparison attached to an invertible square (`04Z4`). -/
@[stacks 04Z4 "set-fibred relative-inertia square comparison"]
def map.squareNatIso
    {X₁ X₁' X₂ X₂' : FiberedCategoryOver.Sets.{u, v, w, vS} C}
    {F₁ : X₁ ⟶ X₁'} {F₂ : X₂ ⟶ X₂'}
    (G : X₁ ⟶ X₂) (G' : X₁' ⟶ X₂') (comm : F₁ ≫ G' ≅ G ≫ F₂) :
    FiberedCategoryOver.Sets.toFunctor F₁ ⋙ FiberedCategoryOver.Sets.toFunctor G' ≅
      FiberedCategoryOver.Sets.toFunctor G ⋙ FiberedCategoryOver.Sets.toFunctor F₂ :=
  FiberedCategoryOver.Sets.toFunctor.compIso F₁ G' ≪≫
    BasedNatIso.toNatIso (Bicategory.InducedBicategory.Iso.toAmbient comm) ≪≫
      (FiberedCategoryOver.Sets.toFunctor.compIso G F₂).symm

end FiberedCategoryOver.Sets.RelativeInertia
end CategoryTheory
