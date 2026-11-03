/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Representable.Faithful
import StacksCheckRecall

/-!
# Faithfulness of morphisms of algebraic stacks

A 1-morphism of algebraic stacks over a scheme `S` is representable by
algebraic spaces if and only if it is faithful, equivalently if and only if
every fibre functor is faithful.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

/- Lemma 94.15.2: for a morphism of algebraic stacks over a scheme, representability
by algebraic spaces, faithfulness, and faithfulness on every fibre are equivalent. -/

section

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}  

end

