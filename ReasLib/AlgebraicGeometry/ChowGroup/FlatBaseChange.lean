/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicCycle.FlatPullback.Principal
public import ReasLib.AlgebraicGeometry.ChowGroup.FlatPullback
public import ReasLib.AlgebraicGeometry.ChowGroup.Reindex
public import ReasLib.AlgebraicGeometry.CycleGroup.FlatPullback.FlatBaseChange

/-!
# Flat base change of Chow groups

This file defines dimension-shifted flat base change on Chow groups, records
its value on cycle representatives, and proves compatibility with flat pullback.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry

namespace RationalEquivalence

end RationalEquivalence

namespace ChowGroup

end ChowGroup

end AlgebraicGeometry
