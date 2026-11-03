/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Dimension
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Quotient

/-!
# Dimensions of quotient and classifying stacks

For a finite-type group scheme acting on a finite-type scheme over a field,
the quotient stack has dimension equal to the difference of their dimensions.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {k : Type u} [Field k]

end AlgebraicGeometry.AlgebraicStack
