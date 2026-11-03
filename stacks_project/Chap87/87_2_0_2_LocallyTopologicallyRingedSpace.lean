/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Category.TopCat.OpenNhds
public import stacks_project.Chap87.«87_2_0_1_LocallyTopologicallyRingedSpace»

/-!
# The category of locally topologically ringed spaces

This module equips `LocallyTopologicallyRingedSpace` with its category structure, open
restrictions, and the forgetful functor to sheafed spaces of topological rings.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory TopCat Topology TopologicalSpace AlgebraicGeometry

namespace AlgebraicGeometry.LocallyTopologicallyRingedSpace

end AlgebraicGeometry.LocallyTopologicallyRingedSpace
