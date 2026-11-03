/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Fpqc
import StacksCheckRecall

/-!
# Algebraic stacks with quasi-affine diagonal and fpqc descent

An algebraic stack over a scheme `S` whose diagonal is quasi-affine satisfies
descent for fpqc coverings of schemes over `S`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open GrothendieckTopology.Cover
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Proposition 106.15.1. An algebraic stack `X` over a scheme `S` whose
1-morphism diagonal `Δ : X ⟶ X ×_S X` is quasi-affine is a stack in groupoids
on the big fpqc site of schemes over `S`. -/

/- For an algebraic stack with quasi-affine diagonal, the fiber functor
`X.p.Fiber U ⟶ DD(𝒰)` is an equivalence for every fpqc covering of schemes
over `S`. -/

end AlgebraicGeometry.AlgebraicStack
