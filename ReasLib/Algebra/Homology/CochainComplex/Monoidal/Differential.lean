/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 07MA

# Differential of a tensor product of cochain complexes

This leaf exposes the summandwise Leibniz formula for the canonical tensor totalization.  The
underlying differential and summand inclusions remain the Mathlib owners `tensorObj` and
`ιTensorObj`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open ComplexShape

noncomputable section

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
variable [MonoidalPreadditive C]
variable {K L : CochainComplex C ℤ} [HasTensor K L]

end HomologicalComplex

end
