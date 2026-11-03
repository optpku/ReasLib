/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.Immersion
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

universe u

/- Lemma 32.4.21: let `S` be a quasi-separated scheme, and let `X = lim_i X_i` be a directed
limit of quasi-compact quasi-separated schemes over `S`. If the transition morphisms
`X_{i'} ⟶ X_i` are closed immersions, each `X_i ⟶ S` is locally of finite type, and the limit
morphism `X ⟶ S` is an immersion, then `X_i ⟶ S` is an immersion for all sufficiently large
`i`. -/

