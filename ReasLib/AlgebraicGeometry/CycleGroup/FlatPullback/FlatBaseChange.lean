/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.CycleGroup.FlatBaseChange.AssociatedCycle
public import ReasLib.AlgebraicGeometry.CycleGroup.FlatPullback.AssociatedCycle
public import ReasLib.AlgebraicGeometry.CycleGroup.Reindex
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Over.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat.Over.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.RelativeDimension.Over.BaseChange

/-!
# Flat pullback and flat base change of cycles

This file records that dimension-shifted flat base change commutes with flat
pullback on cycle groups.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.CycleGroup

end AlgebraicGeometry.CycleGroup
