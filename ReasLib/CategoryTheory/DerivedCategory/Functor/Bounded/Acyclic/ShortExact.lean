/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Acyclic.ShortExact.Left
public import ReasLib.CategoryTheory.Functor.Exactness.ShortExact
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Short Exact Sequences of Bounded Derived-Acyclic Objects

This umbrella exposes the left- and right-derived closure and mapped-short-exactness API.  The
declarations below own the bounded-below right-derived half; the public bounded-above left-derived
dual is provided by `ShortExact.Left`.  Both halves use the canonical acyclicity predicates and do
not depend on a chosen derived category of the source.
-/

open CategoryTheory.Limits

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {𝒜 : Type u₁} {ℬ : Type u₂}
  [Category.{v₁} 𝒜] [Category.{v₂} ℬ]
  [Abelian 𝒜] [Abelian ℬ]
  [HasDerivedCategory.{w} ℬ]
  (F : 𝒜 ⥤ ℬ) [F.Additive] [PreservesFiniteLimits F]
  [F.toBoundedBelowDerived.HasPointwiseRightDerivedFunctor
    (HomotopyCategory.Plus.quasiIso 𝒜)]

end CategoryTheory.Functor
