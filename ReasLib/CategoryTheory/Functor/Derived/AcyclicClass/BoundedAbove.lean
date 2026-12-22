/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Predicate
public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Map
public import
  ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Variable.Map
public import
  ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Variable.Horseshoe
public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.ForgetBound
public import ReasLib.Algebra.Homology.CochainComplex.BoundedAboveReplacement.Resolution.Comparison
public import ReasLib.CategoryTheory.ObjectProperty.Cover
public import ReasLib.Algebra.Homology.HomologicalComplex.ObjectProperty
public import ReasLib.Algebra.Homology.HomotopyCategory.QuasiIso.Bounded
public import ReasLib.Algebra.Homology.HomotopyCategory.Termwise.BoundedAbove
public import ReasLib.CategoryTheory.DerivedCategory.BoundedLocalization
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced.Preadditive
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Left

@[expose] public section

/-!
# Bounded-Above Acyclic Classes

This leaf packages the condition that an additive functor preserves acyclicity on bounded-above
complexes with terms in a chosen object property. It separates local computation from
globalization by termwise replacements and retains source-level essential constancy throughout.
-/

open CategoryTheory
open CategoryTheory.Limits
open ComplexShape

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {A : Type u₁} {B : Type u₂}
  [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B]
  (F : A ⥤ B) [F.Additive]

/-- Stacks 0794: `P` is a bounded-above acyclic class for `F` when `F`
sends every bounded-above acyclic cochain complex with terms in `P` to an
acyclic complex. -/
@[stacks 0794]
class IsBoundedAboveAcyclicClass (P : ObjectProperty A) : Prop where
  /-- Mapping a bounded-above acyclic termwise-P complex preserves acyclicity. -/
  mapAcyclic (K : CochainComplex A ℤ) :
    CochainComplex.minus A K → K.Acyclic → CochainComplex.termsIn P K →
      ((F.mapHomologicalComplex (up ℤ)).obj K).Acyclic

namespace IsBoundedAboveAcyclicClass

variable {F : A ⥤ B} [F.Additive] {P : ObjectProperty A}

section Bounded

variable [HasDerivedCategory.{w} B]

section Existence

end Existence

end Bounded

end IsBoundedAboveAcyclicClass

end CategoryTheory.Functor
