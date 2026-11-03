/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Sets.Opens
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Substack.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Topology
public import ReasLib.CategoryTheory.Fibered.YonedaEvaluation.Groupoids

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.Substack.Open

variable {S : Scheme.{u}} {X : GroupoidsOver S}

end AlgebraicGeometry.AlgebraicStack.Substack.Open
