/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicStack.ValuativeSquare
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Points.Topology

/-!
# Closed points of valuative squares of algebraic stacks

The closed point of the valuation-ring spectrum maps to a point of the target
stack along the bottom arrow of a valuative square.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace ValuativeCommSq

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}
variable   {f : X ⟶ Y}

end ValuativeCommSq

end AlgebraicGeometry.AlgebraicStack
