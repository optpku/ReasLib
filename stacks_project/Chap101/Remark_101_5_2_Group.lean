/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Inertia.Group

/-! Relative inertia, with its explicit multiplication, identity section, and inversion. -/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

