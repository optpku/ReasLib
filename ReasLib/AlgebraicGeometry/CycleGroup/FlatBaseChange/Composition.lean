/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.CycleGroup.FlatBaseChange
public import ReasLib.AlgebraicGeometry.CycleGroup.Reindex
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.DimensionFunction.FlatCompatibility.Composition

/-!
# Flat base change and reindexing of cycle groups

This module brings together dimension-shifted pullback of cycles under flat
base change and transport between equal grading indices. It also re-exports
the dimension-function compatibility interface for composing flat base changes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry

open Scheme.Hom

namespace CycleGroup

end CycleGroup

end AlgebraicGeometry
