/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.FourierMukai.NoDeformations

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/- Lemma 57.16.5: if `k` is algebraically closed, `X` is smooth proper over `k`,
`Y → S` is smooth proper with `S` of finite type over `k`, and `K` is a Fourier--Mukai
kernel of a relative equivalence from `X × S` to `Y` over `S`, then `S` is covered by
opens `U` such that `Y|_U` is `U`-isomorphic to `Y₀ × U` for some `Y₀` smooth proper
over `k`. -/

