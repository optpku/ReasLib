/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.SerreCondition
import StacksCheckRecall

@[expose] public section

universe u

/- Lemma 31.15.5: let `X` be a locally Noetherian scheme and let `D ⊆ X` be an effective
Cartier divisor. If `X` satisfies `(S_k)`, then `D` satisfies `(S_{k - 1})`. -/

