/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pushforward.FiniteLocallyFree

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpace.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

/- Lemma 36.32.4 (1): if a finitely presented module is flat over the base, has proper
support, and all its positive higher direct images vanish, then its pushforward is finite
locally free. -/

/- Lemma 36.32.4 (2): under the same hypotheses, formation of the pushforward commutes
with every cartesian base change: the canonical underived base-change component is invertible. -/

end AlgebraicGeometry.Scheme.Modules
