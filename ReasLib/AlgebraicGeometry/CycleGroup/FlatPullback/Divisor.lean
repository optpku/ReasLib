/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.WeilDivisor
public import ReasLib.AlgebraicGeometry.CycleGroup.FlatPullback.Principal
public import ReasLib.AlgebraicGeometry.CycleGroup.Reindex
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.MeromorphicSection.Pullback

/-!
# Flat pullback of divisors by irreducible components

This file constructs the multiplicity-weighted sum of divisor cycles obtained by pulling a
meromorphic section back to the reduced irreducible components of the source of a flat morphism.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.CycleGroup

open Scheme.Modules.MeromorphicSection

end AlgebraicGeometry.CycleGroup
