/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Module.SchemeTheoreticSupport.EmbeddedPoints

open AlgebraicGeometry

universe u

/- On an affine open, the canonical scheme-theoretic support ideal is the section ideal of the
kernel annihilator sheaf. -/

/- The annihilator of a coherent module on a locally Noetherian scheme is coherent. -/

/- The canonical scheme-theoretic support closed subscheme has no embedded points when the
original coherent module has no embedded associated points. -/

/- Lemma 31.4.7: let `X` be a locally Noetherian scheme and let `ℱ` be a coherent
`𝒪_X`-module without embedded associated points. The kernel annihilator sheaf is coherent and
defines the canonical scheme-theoretic support `Z`, which has no embedded points. Moreover,
`ℱ` is the pushforward of a coherent module on `Z` without embedded associated points and with
support all of `Z`. -/

