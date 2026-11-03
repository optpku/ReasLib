/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.ClosedImmersion
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

universe u

/- Lemma 32.4.20: let `S` be a quasi-compact quasi-separated scheme, and let
`X = lim_i X_i` be a directed limit of quasi-compact quasi-separated schemes over `S` with affine
transition morphisms. If the transition morphisms `X_{i'} ⟶ X_i` are closed immersions, each
`X_i ⟶ S` is locally of finite type, and the limit morphism `X ⟶ S` is a closed immersion, then
`X_i ⟶ S` is a closed immersion for all sufficiently large `i`. -/

