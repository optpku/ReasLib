/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.StrictTransform.EffectiveCartier
import StacksCheckRecall

universe u

/- Lemma 31.33.5 (1)

Let `S` be a scheme, `I` an ideal sheaf on `S`, and `D` an effective Cartier divisor on
`S`. If `b : S' ⟶ S` is the blowup in `I`, then it is also the blowup in `I * D`.
-/

/- Lemma 31.33.5 (2)

With the same notation, let `f : X ⟶ S` and let `ℱ` be a quasicoherent `O_X`-module.
If every local section of `ℱ` supported on the inverse image of `D` is zero, then its strict
transforms relative to the centers `I` and `I * D` agree.
-/

