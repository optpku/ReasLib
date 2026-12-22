/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.IsoComma
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Points
public import ReasLib.CategoryTheory.Fibered.CoGrothendieck.Presheaf
public import ReasLib.CategoryTheory.Fibered.CategoryOver.Cleavage
public import ReasLib.CategoryTheory.Fibered.CategoryOver.HomPresheaf.Naturality
public import ReasLib.CategoryTheory.Sites.LocallyBijective.SheafLift
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.IndexedFunctor.StrongTrans.ToIndexed
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Precomposition
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift.Comparison
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift.Diagram
public import ReasLib.CategoryTheory.Sites.Sheafification.Map
public import ReasLib.CategoryTheory.Fibered.Stack.Stackification.Construction.LocalConditions
public import ReasLib.CategoryTheory.Sites.TypeSheafification
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.FullSubbicategory
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Precomposition
public import ReasLib.CategoryTheory.Category.ULift
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.OfPresheaf
public import ReasLib.CategoryTheory.Fibered.Setoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Setoids.Hom.Equivalence
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Over
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.FiberObject.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Cone
public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Basic
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Diagram

/-!
# 2-commutative square of the iso-comma groupoid

A morphism `f : Hom G H` determines cartesian functors `[g]`, `[f]`, `[U''/R''] ⟶ 𝒮_{U'}`,
and `𝒮_{U'} ⟶ [U'/R']` over `(Sch/S)_fppf`. The invertible `2`-cell has fibre the inverse of
the `R'`-factor of a `U''`-point.
-/

-- Public concrete constructions use private implementation maps and Prop-valued laws.
set_option backward.privateInPublic true

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.GroupoidAlgebraicSpace CategoryTheory.Limits Opposite
open CategoryTheory.CategoryOfElements CategoryTheory.Bicategory
open CategoryTheory.Pseudofunctor.CoGrothendieck
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace.Hom

variable {S : Scheme.{u}} {B : AlgebraicSpace S} {G H : GroupoidAlgebraicSpace B}

private def comparisonLaws {X Y C : Type _} [Category X] [Category Y] [Category C]
    (p : X ⥤ C) (q : Y ⥤ C) (F K : CartesianBasedFunctor p q)
    (homApp : ∀ x : X, F.toFunctor.obj x ⟶ K.toFunctor.obj x)
    (invApp : ∀ x : X, K.toFunctor.obj x ⟶ F.toFunctor.obj x) : Prop :=
  (∀ ⦃x y : X⦄ (g : x ⟶ y),
      F.toFunctor.map g ≫ homApp y = homApp x ≫ K.toFunctor.map g) ∧
    (∀ x : X,
      q.IsHomLift (𝟙 (p.obj x)) (homApp x)) ∧
    (∀ ⦃x y : X⦄ (g : x ⟶ y),
      K.toFunctor.map g ≫ invApp y = invApp x ≫ F.toFunctor.map g) ∧
    (∀ x : X,
      q.IsHomLift (𝟙 (p.obj x)) (invApp x)) ∧
    (∀ x : X, homApp x ≫ invApp x = 𝟙 (F.toFunctor.obj x)) ∧
    (∀ x : X, invApp x ≫ homApp x = 𝟙 (K.toFunctor.obj x))

-- Abstract the functors before checking the identity components: the selected lifts now
-- contain concrete descent data, which need not be unfolded for associativity.

end AlgebraicGeometry.GroupoidAlgebraicSpace.Hom
