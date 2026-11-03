/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.QuasiAffine
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

universe u

/- Lemma 32.4.12: In Situation 32.4.5 if `S` is quasi-affine, then for some `i₀ : I`
the schemes `Sᵢ` for `i₀ ≤ i` are quasi-affine. -/

