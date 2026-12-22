/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Point
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.TwoCell
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Equivalence
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.Slice
public import ReasLib.CategoryTheory.Fibered.InSets.Bicategory
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.YonedaEvaluation.Basic
public import ReasLib.CategoryTheory.Fibered.Cleavage.SliceSection
public import ReasLib.CategoryTheory.Fibered.Cleavage.ReindexIso.Identity
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Composition
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift.Diagram
public import ReasLib.CategoryTheory.Functor.Equivalence.Choice
public import ReasLib.CategoryTheory.Functor.Equivalence.IsEquivalence.OfFaithful
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic
public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.Yoneda

/-!
# Versality at a finite type point

An object `x` of a category fibred in groupoids `X` over `(Sch/S)_fppf`, lying
over a scheme `U` locally of finite type over a locally Noetherian base `S`, is
versal at a finite type point `u0` of `U` when the morphism of predeformation
categories `hat x`, at the canonical residue-field point
`Spec(κ(u0)) ⟶ U`, is smooth.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

/-- The residue field `κ(u0)` as a type. -/
abbrev residueFieldType {U : Scheme.{u}} (u0 : U) : Type u :=
  U.residueField u0

/-- The canonical morphism `Spec(κ(u0)) ⟶ U`. -/
abbrev fromResidueField {U : Scheme.{u}} (u0 : U) :
    Spec (CommRingCat.of (residueFieldType u0)) ⟶ U :=
  U.fromSpecResidueField u0

namespace IsVersalAt

end IsVersalAt

end AlgebraicGeometry.GroupoidsOver
