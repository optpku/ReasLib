/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Stabilizer.RelationAction
public import ReasLib.AlgebraicGeometry.GroupScheme.Torsor.Field
public import ReasLib.AlgebraicGeometry.Scheme.Over.CartesianMonoidal
public import ReasLib.CategoryTheory.Monoidal.Cartesian.Mod.Map

/-!
# Fibres of stabilizer actions

The relation action of a groupoid scheme induces an action of the stabilizer group over the
residue field of each point of the relation base.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme.RelationAction

variable {S : Scheme.{u}} (Q : GroupoidScheme S)

end AlgebraicGeometry.GroupoidScheme.RelationAction
