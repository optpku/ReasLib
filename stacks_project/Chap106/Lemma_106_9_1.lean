/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Morphism.Flat.Blowup

/-!
# Flattening morphisms of algebraic stacks by admissible blowups
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

/- Lemma 106.9.1. Let `f : X ⟶ Y` be a morphism from an algebraic stack to an
algebraic space. Let `V ⊂ Y` be an open subspace. Assume `Y` is quasi-compact
and quasi-separated, `f` is of finite type and quasi-separated, `V` is
quasi-compact, and `X_V` is flat and locally of finite presentation over `V`.
Then there exists a `V`-admissible blowup `Y' ⟶ Y` and a closed substack
`X' ⊂ X_{Y'}` with `X'_V = X_V` such that `X' ⟶ Y'` is flat and of finite
presentation.

The closed substack is represented by a closed replete object property and
its canonical inclusion. Agreement over the open means equivalence over the
base of the canonical restriction projection. -/

end AlgebraicGeometry.AlgebraicStack
