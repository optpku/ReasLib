/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Zero-Object Bridges

This file records the hypothesis-minimal bridge from simultaneous initial and terminal
structures to the canonical zero-object predicate.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] {X : C}

section

variable [HasZeroMorphisms C]

end

end CategoryTheory.Limits
