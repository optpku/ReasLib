/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Etale.FlatUnramified
import StacksCheckRecall

/-!
# Characterizations of étale morphisms of algebraic stacks

A morphism of algebraic stacks is étale if and only if it is locally of finite
presentation, flat, and unramified, equivalently if and only if it is locally
of finite presentation, flat, and its relative 2-diagonal is étale.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack.Etale

/- Lemma 101.36.10: Let `f : X ⟶ Y` be a morphism of algebraic stacks. The
following are equivalent: `Etale f`; `LocallyOfFinitePresentation f`, `Flat f`,
and `Unramified f`; and `LocallyOfFinitePresentation f`, `Flat f`, and
`Etale (Hom.diagonal f)`.

Stacks writes the diagonal of `f` as `Δ : X ⟶ X ×_Y X`; the Lean morphism is
`Hom.diagonal f : X ⟶ TwoFibreProduct.apex f f`. -/

/- A morphism of algebraic stacks is étale if and only if it is locally of
finite presentation, flat, and unramified. -/

/- A morphism of algebraic stacks is étale if and only if it is locally of
finite presentation, flat, and its relative 2-diagonal is étale. -/

/- An étale morphism of algebraic stacks is locally of finite presentation. -/

/- An étale morphism of algebraic stacks is flat. -/

/- A locally of finite presentation, flat, unramified morphism of algebraic
stacks is étale. -/

/- A locally of finite presentation, flat morphism of algebraic stacks whose
relative 2-diagonal is étale is étale. -/

end AlgebraicGeometry.AlgebraicStack.Etale
