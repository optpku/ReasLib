/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.PurelyInseparable

@[expose] public section

open AddSubgroup

universe u

/- Lemma 44.7.2: for a quasi-compact and quasi-separated scheme `X` over a field `k` of
positive characteristic `p`, with `k ≃ Γ(X, 𝒪_X)`, purely inseparable extension of scalars
bijects the `n`-torsion Picard classes whenever `n` is prime to `p`. -/

