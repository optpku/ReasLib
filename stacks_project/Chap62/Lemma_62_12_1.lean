/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ChowGroup.Gysin.Pushforward

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

/- Lemma 62.12.1: for a proper morphism `f : X' ⟶ X` of schemes locally of finite type
over a universally catenary base with dimension function `δ`, and a Gysin pair given by
an invertible module `ℒ` with section `s` (so `i = zeroSchemeι ℒ s` and
`D = zeroScheme ℒ s`), if the restriction of `ℒ` to `D` is trivial then cycle-level
Gysin commutes with proper pushforward along the cartesian square of
`zeroSchemePullbackOverHom f ℒ s`. -/

end AlgebraicGeometry.Scheme.Modules
