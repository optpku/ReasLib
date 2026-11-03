/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.MultiplicativeGroup.Algebraic
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Quotient
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Dimension

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

open GroupoidAlgebraicSpace GroupoidScheme

end AlgebraicGeometry.AlgebraicStack
