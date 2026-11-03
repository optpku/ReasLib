/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.FormallySmooth
import StacksCheckRecall

/-!
# Reformulation of formal smoothness

A morphism of algebraic stacks is formally smooth if and only if every
first-order affine thickening diagram has a nonempty category of dotted arrows.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry FiberedCategoryOver.Groupoids
open Bicategory
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 106.8.2. A morphism of algebraic stacks is formally smooth if and only if
every first-order affine thickening diagram, with its specified comparison,
has a nonempty category of dotted arrows. -/

end AlgebraicGeometry.AlgebraicStack
