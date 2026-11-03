/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocalizedChern.ClosedCover.Pushforward
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

/- Lemma 42.47.4 (1): if a perfect complex `E` on `X` restricts to zero on `X₁`,
then proper pushforward of its localized Newton class from `X₂` is the ambient Newton
class of `E`. -/

/- Lemma 42.47.4 (2): if a perfect complex `E` on `X` restricts on `X₁` to a
degree-zero finite locally free module of rank less than `p`, then proper pushforward of
its localized Chern class from `X₂` is the ambient Chern class of `E`. -/

end AlgebraicGeometry.LocalizedChern
