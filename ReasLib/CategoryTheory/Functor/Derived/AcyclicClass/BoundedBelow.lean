/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Predicate
public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Map
public import ReasLib.CategoryTheory.Localization.LocalizerMorphism.Resolution.Right.Map.Preadditive
public import
  ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Variable.Map.Preadditive
public import
  ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Variable.Horseshoe
public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.ForgetBound
public import ReasLib.Algebra.Homology.CochainComplex.BoundedBelowReplacement.Resolution.Comparison
public import ReasLib.CategoryTheory.ObjectProperty.Cover
public import ReasLib.Algebra.Homology.HomologicalComplex.ObjectProperty
public import ReasLib.Algebra.Homology.HomotopyCategory.QuasiIso.Bounded
public import ReasLib.Algebra.Homology.HomotopyCategory.Termwise.BoundedBelow
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Below.Basic
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt
public import Mathlib.CategoryTheory.ObjectProperty.InheritedFromHom
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Bounded-Below Acyclic Classes

This leaf packages the property that an additive functor preserves acyclicity on bounded-below
complexes whose terms lie in a chosen object property. It separates the local computation
criterion from globalization by termwise replacements, and retains source-level essential
constancy throughout.
-/

open CategoryTheory
open ComplexShape

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B]
  (F : A ⥤ B) [F.Additive]

/-- A bounded-below acyclic class for F is an object property such that F sends every
bounded-below acyclic complex with terms in that property to an acyclic complex. -/
@[stacks 05TA "bounded-below acyclic class"]
class IsBoundedBelowAcyclicClass (P : ObjectProperty A) : Prop where
  /-- Mapping a bounded-below acyclic termwise-P complex preserves acyclicity. -/
  mapAcyclic (K : CochainComplex A ℤ) :
    CochainComplex.plus A K → K.Acyclic → CochainComplex.termsIn P K →
      ((F.mapHomologicalComplex (up ℤ)).obj K).Acyclic

namespace IsBoundedBelowAcyclicClass

variable {F : A ⥤ B} [F.Additive] {P : ObjectProperty A}

section Global

variable [HasDerivedCategory.{w} B]

end Global

end IsBoundedBelowAcyclicClass

end CategoryTheory.Functor
