/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Morphism.QuasiCompact
import StacksCheckRecall

/-!
# Composition of quasi-compact morphisms of algebraic stacks

The composition of a pair of quasi-compact morphisms of algebraic stacks is
quasi-compact.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

/- Lemma 101.7.4: The composition of a pair of quasi-compact morphisms of
algebraic stacks is quasi-compact. -/

