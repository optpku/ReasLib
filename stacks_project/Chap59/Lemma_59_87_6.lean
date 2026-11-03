/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Connected

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u

/- Lemma 59.87.6: if `f : X ⟶ S` is flat and every geometric point `x̄` of `X`
has geometrically connected fibres for the induced map of strict henselizations
`O_{S, f(x̄)}^{sh} ⟶ O_{X, x̄}^{sh}`, then for every cartesian square
with `g : T ⟶ S` quasi-compact and quasi-separated and every sheaf of sets
`F` on `T` étale, the comparison
`pullbackAlong f (pushforwardAlong g F) ⟶
  pushforwardAlong h (pullbackAlong e F)`
is an isomorphism, i.e. `f⁻¹ g_* F = h_* e⁻¹ F`. -/

