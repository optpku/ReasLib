/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Morphism.QuasiCompact.BaseChange
import StacksCheckRecall

/-!
# Base change of quasi-compact morphisms of algebraic stacks

The base change of a quasi-compact morphism of algebraic stacks by any
morphism of algebraic stacks is quasi-compact.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open Bicategory
open scoped Bicategory

universe u

/- Lemma 101.7.3: The base change of a quasi-compact morphism of algebraic
stacks by any morphism of algebraic stacks is quasi-compact. -/

