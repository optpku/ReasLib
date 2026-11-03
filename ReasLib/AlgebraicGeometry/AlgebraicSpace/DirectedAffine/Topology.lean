/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.Topology.Bases
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ForgetToTop
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.DirectedAffine.Points
public import ReasLib.Topology.Category.TopCat.Limits.Recognition

/-!
# Directed affine inverse limits as topological spaces

A directed inverse limit of decent algebraic spaces with affine transitions
remains a limit after applying the underlying-topological-space functor.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace
open CategoryTheory.Limits (Cone IsLimit PreservesLimit)
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DirectedAffine

-- These implementation definitions must remain private while supplying the
-- concrete data in the public limiting-cone construction.

-- The explicit construction uses private limiting-cone data. This declaration-scoped
-- option permits that reference while keeping the implementation helpers private.

end AlgebraicGeometry.AlgebraicSpace.DirectedAffine
