/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Graph.Codimension
public import ReasLib.AlgebraicGeometry.Correspondence.Graph

@[expose] public section

open CategoryTheory TopologicalSpace
open CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Example 45.3.2 (1): for a morphism `f : Y ⟶ X` of smooth projective schemes and a
clopen decomposition of `X` into equidimensional strata `Xd d` of dimension `d`, the part of
the graph over `Xd d` has pure codimension `d`. -/

/- Example 45.3.2 (2): the graph cycle has degree-zero support. -/

/- Example 45.3.2 (3): the rational graph construction gives a concrete degree-zero bivariant
correspondence from `X` to `Y`. -/

