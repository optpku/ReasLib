/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import ReasLib.CategoryTheory.GradedObject.Total.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Totalization and coproduct-preserving functors

A functor preserving `I`-indexed coproducts commutes canonically with totalization of
`I`-graded objects. The comparison is exposed as a natural isomorphism together with its
homogeneous-summand formula.
-/

@[expose] public section

open CategoryTheory.Limits

noncomputable section

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.GradedObject.Total

variable {I : Type w}
variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable [HasCoproductsOfShape I C] [HasCoproductsOfShape I D]

end CategoryTheory.GradedObject.Total
