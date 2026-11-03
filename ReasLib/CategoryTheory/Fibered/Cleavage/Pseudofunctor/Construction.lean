/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Cleavage.Pseudofunctor.Coherence
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Pseudofunctor associated to a cleavage

The concrete owner is a mathlib `Pseudofunctor`. Its non-Prop data consists of the standard
fibers, chosen reindexing functors, and the canonical unit and composition comparisons.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Functor
open Opposite
open scoped CategoryTheory.Bicategory

variable {C : Type u₁} [Category.{v₁} C]
variable {S : Type u₂} [Category.{v₂} S]

namespace Functor.Cleavage

variable {p : S ⥤ C} (χ : p.Cleavage)

end Functor.Cleavage

end CategoryTheory
