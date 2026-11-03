/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Extension
import StacksCheckRecall

universe u

/- Lemma 31.28.2: let `X` be a locally Noetherian scheme, let `U ⊆ X` be an open subscheme,
 and let `D ⊆ U` be an effective Cartier divisor. If every stalk `𝒪_{X,x}` at a point
of `X \ U` is a unique factorization domain, then `D` extends to an effective Cartier divisor
`D' ⊆ X`; equivalently, the restriction of `D'` to `U` is `D`. -/

