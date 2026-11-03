/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.Data.List.TFAE
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Additive Functors and Binary Biproduct Comparisons

This module characterizes additivity by either of the canonical comparison
morphisms for binary biproducts.  The target is only required to have binary
biproducts: a zero object in the target is not part of the criterion.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

open Limits ZeroObject

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [HasZeroObject C] [HasBinaryBiproducts C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D]
  [HasBinaryBiproducts D]
variable (F : C ⥤ D)

end CategoryTheory.Functor
