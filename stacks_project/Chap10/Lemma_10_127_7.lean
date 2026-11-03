/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.RingTheory.FinitePresentation
public import ReasLib.RingTheory.Algebra.TensorProduct.Map
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra
public import ReasLib.RingTheory.DirectLimit.Algebra.Tensor
public import ReasLib.RingTheory.DirectLimit.Algebra.BaseChange.FiniteType
public import ReasLib.RingTheory.DirectLimit.Algebra.BaseChange.FinitePresentation

/-!
# Descent from filtered colimits

@stack 05N8

The neutral direct-limit layer owns stage tensor maps and finite-type or finite-presentation
descent.  This file retains the source-facing `CommAlgCat` formulation of the four clauses.
-/

@[expose] public section

open CategoryTheory Limits
open scoped TensorProduct Algebra.TensorProduct.Right

universe u v

section

variable {A : Type u} [CommRing A]
variable {B C : Type u} [CommRing B] [CommRing C] [Algebra A B] [Algebra A C]

end

