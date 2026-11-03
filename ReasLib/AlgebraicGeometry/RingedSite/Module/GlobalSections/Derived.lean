/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import ReasLib.Algebra.Homology.DerivedCategory.AddCommGrpCat
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Additive
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced.Preadditive
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived sections of module sheaves on ringed sites

This module provides the unbounded derived global-sections and objectwise-sections functors on
the module category of an arbitrary ringed site.
-/

@[expose] public section

open CategoryTheory
open ComplexShape
open Opposite

noncomputable section

universe z u v w

namespace RingedSite.Hom

-- Local instance justification (defeq pin): generic total-right-derived APIs must align with the canonical RingedSite.Hom.ModuleDerived presentation.

namespace ModuleSections

end ModuleSections

end RingedSite.Hom

namespace RingedSiteDerivedSections

/-- Scoped notation for the unbounded derived global-sections functor on a ringed site. -/
scoped macro:max "RΓ[" X:term "]" : term =>
  `(RingedSite.Hom.moduleGlobalSectionsDerived $X)

end RingedSiteDerivedSections

-- These derived functors are the canonical total right derived constructions of the localization
-- functors above.
