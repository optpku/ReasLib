/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.DeligneMumford
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Dimension
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicStack.QuasiSeparated

/-!
# Dimension of Deligne–Mumford stacks

This module gathers the imports for studying the dimension of Deligne–Mumford
stacks. It re-exports the extended-integer dimension arithmetic used for
locally Noetherian algebraic stacks, the topology on stack points defined
using smooth surjective atlases, and the theory of absolute quasi-separatedness
for algebraic stacks.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.DeligneMumfordStack

open AlgebraicStack

end AlgebraicGeometry.DeligneMumfordStack
