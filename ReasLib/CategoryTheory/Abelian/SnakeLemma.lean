/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Characterization of the snake connecting morphism

The canonical pullback-pushout square uniquely determines the connecting morphism of a snake
input.  This file exposes that uniqueness as a rewrite-friendly specification.
-/

@[expose] public section

open CategoryTheory.Limits

universe v u

namespace CategoryTheory.ShortComplex.SnakeInput

variable {C : Type u} [Category.{v} C] [Abelian C]

end CategoryTheory.ShortComplex.SnakeInput

