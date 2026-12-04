/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowGroup.FlatBaseChange
public import ReasLib.AlgebraicGeometry.ChowGroup.Pushforward
public import ReasLib.AlgebraicGeometry.ChowGroup.Reindex
public import ReasLib.AlgebraicGeometry.CycleGroup.FlatBaseChange.Composition

/-!
# Flat base change, pushforward, and reindexing

This module reexports dimension-shifted flat base change and proper pushforward
on Chow groups, together with transport across equal grading indices. It also
exposes the cycle-group imports for working with composites of flat base changes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry

open Scheme.Hom

namespace ChowGroup

end ChowGroup

end AlgebraicGeometry
