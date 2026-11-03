/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.CategoryTheory.Abelian.Refinements
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Kernels and cokernels of morphisms of short complexes

The category of short complexes in an abelian category is itself abelian.  Consequently the
kernel and cokernel of a morphism are the canonical owners for the componentwise kernel and
cokernel rows.
-/

@[expose] public section

open CategoryTheory.Limits

universe v u

namespace CategoryTheory.ShortComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {S₁ S₂ : ShortComplex C}

end CategoryTheory.ShortComplex

