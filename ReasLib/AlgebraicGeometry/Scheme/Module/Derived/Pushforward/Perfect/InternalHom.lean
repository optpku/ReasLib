/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect.Duality
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.CohomologyBaseChange.InternalHomPushforward.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Pushforward.Perfect.Tensor

/-!
# Internal Hom and derived pushforward of perfect complexes

This module reexports closed monoidal duality of perfect complexes and the derived
pushforward and tensor framework for perfect complexes. It also makes available the
base-change comparison for the derived pushforward of internal Hom with termwise
quasi-coherent coefficients flat over the base.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.DerivedCategory
open CategoryTheory.MonoidalClosed
open AlgebraicGeometry.RingedSpace.ModuleDerived
open AlgebraicGeometry.Scheme.DerivedQCoh
open RingedSite.Hom.DerivedAdjunction
open scoped CartesianClosed

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived

end AlgebraicGeometry.Scheme.ModuleDerived
