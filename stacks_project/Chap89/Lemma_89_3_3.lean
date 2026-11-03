/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IsoOverClosedPoints.Fiber

/-!
# Fibres of morphisms corresponding under family excision
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u v

/- Lemma 89.3.3: let `X`, `x i`, `U i ⟶ X`, `u i` be as in 89.3.0.1. If
`f : Y ⟶ X` corresponds to `g i : Y i ⟶ U i` under `F`, then
`Y_{x i} ≅ (Y i)_{u i}` as algebraic spaces. Here `F` is
`excisionFamilyFunctor`, the morphism `g i` is the structure morphism of
`(excisionFamilyFunctor X x hx hx_inj U hU_affine hU_elem hU).obj Y i`,
and the fibres are the
scheme-theoretic algebraic-space fibres `fieldFiber` over the residue-field
points of `x i` and of `u i`. The identification is induced by
`Spec(κ(u i)) ⟶ Spec(κ(x i))` being an isomorphism, which holds because
each `U i` is elementary. -/

