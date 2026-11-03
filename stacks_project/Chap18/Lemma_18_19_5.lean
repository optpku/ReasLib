/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Ambient
import StacksCheckRecall

/-!
# Lemma 18.19.5

Compatibility facade for the reusable ambient-localization triangle API.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace RingedSite.Localization

variable  [UnivLE.{max u v, w}]

/- Lemma 18.19.5 (04IY): localization at `U` gives a canonical morphism from the localized
ringed topos to the ambient ringed topos. -/

/- Lemma 18.19.5 (04IY): for `f : V ⟶ U`, relocalization from `V` to `U` followed by the
ambient-localization morphism is canonically `2`-isomorphic to localization at `V`. -/

end RingedSite.Localization
