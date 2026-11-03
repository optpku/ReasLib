/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Monomorphism.Composition
import StacksCheckRecall

/-!
# Composition of monomorphisms of algebraic stacks

The composition of monomorphisms of algebraic stacks is a monomorphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

/- Lemma 100.8.3: compositions of monomorphisms of algebraic stacks are
monomorphisms. -/

