/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Point
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import ReasLib.CategoryTheory.Fibered.Groupoids.Bicategory
public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.Scheme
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

/-!
# Yoneda-induced predeformation morphisms

An object over a scheme determines a canonical morphism from the fibred slice by the
2-Yoneda construction, and hence a based functor between the associated predeformation
categories.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor
open FiberedCategoryOver.Groupoids (toFunctor  )

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.Predeformation

/-- The residue field `κ(u0)` of a point of a scheme `U`. -/
abbrev residueType {S : Scheme.{u}} (U : Over S) (u0 : U.left) : Type u :=
  IsLocalRing.ResidueField (U.left.presheaf.stalk u0)

/-- The morphism `Spec κ(u0) ⟶ S` obtained by composing the canonical residue-field
point of `u0` with `U ⟶ S`. -/
abbrev residuePointToS {S : Scheme.{u}} (U : Over S) (u0 : U.left) :
    Spec (CommRingCat.of (residueType U u0)) ⟶ S :=
  U.left.fromSpecResidueField u0 ≫ U.hom

variable {S : Scheme.{u}} [IsLocallyNoetherian S]
variable {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ]
variable (openImmersion : Spec (CommRingCat.of Λ) ⟶ S) [IsOpenImmersion openImmersion]
variable (U : Over S) (u0 : U.left)
variable [Algebra Λ (residueType U u0)]
variable [Module.Finite Λ (residueType U u0)]
variable (kToS : Spec (CommRingCat.of (residueType U u0)) ⟶ S)
variable [LocallyOfFiniteType kToS]
variable (h_factor :
    Spec.map (CommRingCat.ofHom (algebraMap Λ (residueType U u0))) ≫ openImmersion =
      kToS)
variable (h_kToS : kToS = residuePointToS U u0)
variable (X : FiberedCategoryOver.Groupoids.{u + 1, u, u + 1, u} (Over S))
variable (x : X.p.Fiber U)

end AlgebraicGeometry.GroupoidsOver.Predeformation
