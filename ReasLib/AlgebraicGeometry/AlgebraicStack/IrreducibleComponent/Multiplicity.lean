/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.IrreducibleComponent.Multiplicity
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Topology
public import Mathlib.Order.Lattice.Nat

/-!
# Multiplicities of irreducible components of algebraic stacks

The multiplicity of an irreducible component of a locally Noetherian algebraic
stack is the scheme-level multiplicity of any dominating smooth locally
Noetherian scheme chart. Independence of the chart is recorded separately; the
numerical value is observable `ℕ`-valued data.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace ComponentChart

end ComponentChart

end AlgebraicGeometry.AlgebraicStack

