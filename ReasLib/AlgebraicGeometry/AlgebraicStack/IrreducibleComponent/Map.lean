/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Irreducible
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Topology

/-!
# Irreducible components of algebraic stacks

This module re-exports the topology of algebraic-stack point spaces, the
Noetherian theory of algebraic stacks, and the general topology of irreducible
sets. The topology on stack points is tested along smooth surjective scheme
atlases. Irreducible components are maximal irreducible subsets of the point
space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

end AlgebraicGeometry.AlgebraicStack
