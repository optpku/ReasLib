/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.DeligneMumford.Dimension
public import ReasLib.AlgebraicGeometry.AlgebraicStack.ScalingQuotient
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Classifying.MultiplicativeGroup
import StacksCheckRecall

/-!
# Dimension of Deligne–Mumford stacks versus the space of points

For quasi-separated locally Noetherian Deligne–Mumford stacks, local dimension
agrees with local topological dimension. The scaling quotient and the classifying
stack of the multiplicative group illustrate the difference for Artin stacks.
-/

open CategoryTheory AlgebraicGeometry
open AlgebraicStack
open scoped AlgebraicGeometry Bicategory

universe u

/- Remark 107.5.6: for a quasi-separated locally Noetherian Deligne–Mumford stack,
local dimension agrees with the local topological Krull dimension. -/

/- The scaling quotient has exactly two orbit points. -/

/- The nonzero orbit specializes to the zero orbit. -/

/- The space of points of the scaling quotient has dimension one. -/

/- The scaling quotient has stack dimension zero at every point. -/

/- The multiplicative-group classifying stack has a unique point. -/

/- The multiplicative-group classifying stack has dimension minus one at every point. -/

