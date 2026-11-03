/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.FieldTheory.GeometricRegularity.Directed
public import Mathlib.FieldTheory.Separable
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Separable Changes of the Base Field

Geometric regularity is invariant under separable algebraic changes of its
ground field.  The API is attached to the geometric-regularity owner so that
consumers need not import the Chapter 10 source proof.

@stack 07QH
-/

@[expose] public section

namespace Algebra.IsGeometricallyRegular

universe u v w

end Algebra.IsGeometricallyRegular
