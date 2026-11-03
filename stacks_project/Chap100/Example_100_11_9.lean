/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.ResidualGerbe
import StacksCheckRecall

/-!
# Residual gerbes of schemes and algebraic spaces

The residue-field monomorphism of a scheme is a residual gerbe. For an
algebraic space the residual gerbe at a point always exists, and is the
residual space of Decent Spaces, Section 68.13.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

/- Example 100.11.9 (1): The canonical residue-field inclusion of a scheme
point is its residual gerbe. -/

/- Example 100.11.9 (2): Every point of an algebraic space has a residual space. -/

