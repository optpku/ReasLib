/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Coherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward.BoundedBelow
public import ReasLib.AlgebraicGeometry.Scheme.Module.Support.Proper
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded

/-!
# Coherent cohomology and derived pushforward

This module reexports coherent sheaves of modules, cohomology sheaves and bounded
cohomology subcategories, together with bounded-below and unbounded derived
pushforward on ringed spaces. It also makes available Noetherian schemes and
proper support for scheme modules, defined using the closure of their support.
-/

@[expose] public section

open CategoryTheory
open DerivedCategory.TStructure

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived

end AlgebraicGeometry.Scheme.ModuleDerived
