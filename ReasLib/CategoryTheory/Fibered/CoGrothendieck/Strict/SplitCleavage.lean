/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Split
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import Mathlib.Tactic.CrossRefAttribute

/-!
# Canonical splitting of strict co-Grothendieck projections

This leaf owns the canonical split cleavage on the co-Grothendieck projection of a strict
contravariant `Cat`-valued functor.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open Opposite
open scoped CategoryTheory.Bicategory

variable {C : Type u₁} [Category.{v₁} C]

namespace Pseudofunctor.CoGrothendieck

end Pseudofunctor.CoGrothendieck

end CategoryTheory
