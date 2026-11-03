/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.OpenImmersion
import StacksCheckRecall

universe u

open IsLocalRing

@[expose] public section

namespace AlgebraicGeometry.Scheme.Modules

/- Proposition 51.8.7 (Kollár): for a coherent module `ℱ` on an open subscheme
`U` of a locally Noetherian scheme `X`, the pushforward `(pushforward U.ι).obj ℱ`
is coherent exactly when every associated point of `ℱ`, every point of its reduced
point closure outside `U`, and every associated prime of the completed local ring
at that point satisfy the dimension bound `2 ≤ ringKrullDim (Ahat ⧸ p)`. -/

end AlgebraicGeometry.Scheme.Modules
