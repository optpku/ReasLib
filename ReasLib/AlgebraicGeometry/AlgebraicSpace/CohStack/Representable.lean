/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Category.ULift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth
public import ReasLib.CategoryTheory.Bicategory.Equivalence.Pseudofunctor.Mapping
public import ReasLib.CategoryTheory.Bicategory.Equivalence.Calculus.Composition
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Iso
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Bicategorical
public import ReasLib.CategoryTheory.Fibered.BasedCategory.InGroupoids.PseudoPullback
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
public import ReasLib.CategoryTheory.Category.ULift
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Basic
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence

/-!
# Algebraic-space representations of lifted groupoid fibrations
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver BasedFunctor BasedNatIso
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupScheme.Classifying

variable {S : Scheme.{u}}

/-- The universe-lifted slice projection of a scheme over `S`. -/
def sliceProjection (U : Over S) : ULiftHom.{u + 1} (Over U) ⥤ Over S :=
  (ULiftHom.down : ULiftHom.{u + 1} (Over U) ⥤ Over U) ⋙ Over.forget U

/-- The universe-lifted category-of-elements projection of an algebraic space. -/
def toGroupoidsProjection (F : AlgebraicSpace S) :
    ULiftHom.{u + 1} F.functorOfPoints.Elementsᵒᵖ ⥤ Over S :=
  (ULiftHom.down : ULiftHom.{u + 1} F.functorOfPoints.Elementsᵒᵖ ⥤
      F.functorOfPoints.Elementsᵒᵖ) ⋙
    (CategoryOfElements.π F.functorOfPoints).leftOp

namespace Smooth

end Smooth

namespace Surjective

end Surjective

/-- The universe-lifted slice-change functor induced by a morphism in `Over S`. -/
def overMapFunctor {U V : Over S} (h : U ⟶ V) :
    ULiftHom.{u + 1} (Over U) ⥤ ULiftHom.{u + 1} (Over V) :=
  (ULiftHom.down : ULiftHom.{u + 1} (Over U) ⥤ Over U) ⋙
    Over.map h ⋙
    (ULiftHom.up : Over V ⥤ ULiftHom.{u + 1} (Over V))

end AlgebraicGeometry.GroupScheme.Classifying
