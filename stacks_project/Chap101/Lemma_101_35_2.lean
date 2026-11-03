/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Etale.Composition
import StacksCheckRecall

/-!
# Composition of étale morphisms of algebraic stacks

The composition of a pair of étale morphisms of algebraic stacks is étale.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace Etale

/- Lemma 101.35.2: The composition of étale morphisms is étale.

Stacks writes the composition as `g ∘ f`; the Lean composite is `f ≫ g`. -/

end Etale

end AlgebraicGeometry.AlgebraicStack
