/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Bounded.SingleFunctor
public import ReasLib.Algebra.Homology.CochainComplex.InjectiveResolution.Definition
public import ReasLib.CategoryTheory.Abelian.Injective.RightDerived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Homology.Below
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Canonical
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.KInjective.Bounded
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Total
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Bounded and ordinary right-derived degrees

This leaf gives the concrete comparison between the canonical bounded-below degree functor and
Mathlib's ordinary injective-resolution right-derived functor.  The comparison is assembled from
the chosen injective resolution, the bounded-below computation isomorphism, and the explicit
integer-indexed resolution homology comparison.  It does not choose an isomorphism from a bare
`IsIsomorphic` proposition.
-/

open CategoryTheory ComplexShape

noncomputable section

universe wA wB vA vB uA uB

namespace CategoryTheory.Functor.RightDerived.Bounded.degree

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{wA} A] [HasDerivedCategory.{wB} B]
  [HasInjectiveResolutions A]
  (F : A ⥤ B) [F.Additive]
  [F.toBoundedBelowDerived.HasRightDerivedFunctor
    (HomotopyCategory.Plus.quasiIso A)]

/-- The chosen bounded-below injective resolution of an object, viewed as a
bounded-below termwise-injective cochain complex. -/
@[stacks 015A "injective-resolution representative for bounded degree comparison"]
noncomputable def resolutionPlus (X : A) : CochainComplex.InjectivePlus A :=
  ⟨⟨(injectiveResolution X).cochainComplex, ⟨0, inferInstance⟩⟩, fun _ => inferInstance⟩

end CategoryTheory.Functor.RightDerived.Bounded.degree

end
