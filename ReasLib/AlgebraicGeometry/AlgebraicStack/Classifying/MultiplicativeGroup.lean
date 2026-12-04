/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.MultiplicativeGroup.Algebraic
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Quotient
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Dimension

/-!
# Background for the classifying stack of the multiplicative group

This module re-exports the multiplicative group scheme, the framework for
quotient and classifying stacks of group schemes, and dimension theory for
locally Noetherian algebraic stacks. In the quotient description, the
classifying stack of the multiplicative group is the quotient of the base
scheme by the trivial action of the multiplicative group.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

open GroupoidAlgebraicSpace GroupoidScheme

end AlgebraicGeometry.AlgebraicStack
