/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RingedSite.Faithfulness
import StacksCheckRecall

/-!
# Recovering morphisms of algebraic spaces from small étale ringed topoi

Two morphisms of algebraic spaces over a scheme that become `2`-isomorphic as morphisms of
small étale ringed topoi are equal.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 66.28.3: let `S` be a scheme. Let `X`, `Y` be algebraic spaces over `S`. Any two
morphisms `a, b : X ⟶ Y` of algebraic spaces over `S` for which there exists a `2`-isomorphism
`(a_small, a^♯) ≅ (b_small, b^♯)` in the `2`-category of ringed topoi are equal. Here
`(a_small, a^♯)` is `ringedToposHom a`, with `a_small = (ringedToposHom a).toTopos` and
`a^♯ = (ringedToposHom a).structureMap`. -/

end AlgebraicGeometry.AlgebraicSpace
