/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Ideal.AssociatedGraded.Module

/-!
# Tensor maps to associated graded pieces

@stack 0AS8

This leaf owns the canonical map from the tensor product with an ideal-power
quotient to the corresponding associated graded module piece.
-/

@[expose] public section

open scoped Pointwise TensorProduct

universe u v

namespace Ideal.AssociatedGraded

variable {R : Type u} [CommRing R]

end Ideal.AssociatedGraded
