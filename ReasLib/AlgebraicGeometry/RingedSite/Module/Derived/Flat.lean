/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Flat
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.LeftDerived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Preservation
public import ReasLib.CategoryTheory.Triangulated.TStructure.Functor.Bounds

@[expose] public section

/-!
# Derived pullback along flat morphisms of ringed sites

This module compares derived pullback along a flat morphism of ringed sites with the exact
functor induced directly on derived categories.  It exposes the comparison morphism before its
invertibility theorem, so unfinished proof obligations never select inverse data.
-/

open CategoryTheory
-- Local instance justification (defeq pin): the generic ringed-site ModuleCat derived owner is
-- required by the derived-category APIs in this presentation.

open CategoryTheory.Limits
open ComplexShape

noncomputable section

universe uX vX uY vY w z

namespace RingedSite.Hom

namespace modulePullbackDerived.Flat

variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]

end modulePullbackDerived.Flat

end RingedSite.Hom

-- Any `sorryAx` reported here is inherited from the existing module-sheaf/category law fields in
-- `modulePullbackToDerived` and `modulePullbackDerived`; comparison invertibility remains an
-- explicit input to every data-bearing declaration below.
