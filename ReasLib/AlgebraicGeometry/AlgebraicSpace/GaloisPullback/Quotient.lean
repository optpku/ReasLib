/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.GroupAction
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientSheaf
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Precomposition
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GaloisPullback.Cover

/-!
# Fppf quotient of the Galois pullback

This module records the algebraic space `X = U / G` as the fppf quotient sheaf of
`ofAut action`, converts it to a groupoid fibration over `Spec algebraicQ`, and
packages the composite `Spec algebraicQ ⟶ U ⟶ X`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.PreRelation
open FiberedCategoryOver
open FiberedCategoryOver.Groupoids ( ofBasedFunctor toFunctor)
open scoped Bicategory

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace.GaloisPullback

/-- The universe-raised representable presheaf of the cover. -/
abbrev coverPresheaf : (Over base)ᵒᵖ ⥤ Type 1 :=
  ((Scheme.fppfTopology.over base).uliftYoneda.{1}.obj cover).obj

/-- `coverPresheaf` is the underlying presheaf of `uliftYoneda.obj cover`. -/
theorem coverPresheaf_eq :
    coverPresheaf =
      ((Scheme.fppfTopology.over base).uliftYoneda.{1}.obj cover).obj := rfl

end AlgebraicGeometry.AlgebraicSpace.GaloisPullback
