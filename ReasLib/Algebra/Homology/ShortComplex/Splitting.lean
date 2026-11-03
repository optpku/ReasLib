/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Basic

/-! # Translation and difference of short-complex splittings -/

@[expose] public section

namespace CategoryTheory.ShortComplex.Splitting

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] {S : ShortComplex C}

end CategoryTheory.ShortComplex.Splitting
