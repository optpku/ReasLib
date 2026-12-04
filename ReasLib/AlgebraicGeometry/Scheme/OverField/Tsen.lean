/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.Cr
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Product
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Imports for Tsen's theorem

This module re-exports function fields of schemes, algebraically closed fields,
and the dimension and product APIs for varieties over a field. It also exports
the `C_r` property, which asks for a nontrivial zero of each homogeneous
polynomial of positive degree `d` in more than `d ^ r` variables.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.SchemeOverField

end AlgebraicGeometry.SchemeOverField
