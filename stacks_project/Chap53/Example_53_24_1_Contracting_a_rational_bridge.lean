/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.RationalBridge.Contraction
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

@[expose] public section

/- Example 53.24.1 (Contracting a rational bridge): a proper one-dimensional nodal scheme with
constant global functions admits a contraction of every rational bridge, preserving the
curve invariants, the structure sheaf, first higher direct image, and genus. -/

