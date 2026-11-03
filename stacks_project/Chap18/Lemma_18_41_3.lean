/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.BaseChange.OfSites
import StacksCheckRecall

/-!
# Lemma 18.41.3

Compatibility facade for module base change under the finality criterion.  The four site functors
and their final square remain explicit.  `FinalSquare.ModuleLift` packages exactly the additional
module-linear and structure-ring coherence needed to lift the sheaf-level Beck--Chevalley map; it
does not assume that the resulting module comparison is invertible.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u₀ v₀ u₁ v₁ u₂ v₂ u₃ v₃ w z

namespace RingedSite.Hom.FinalSquare

/- The sheaf-level finality theorem used by the module-linear lift. -/

/- Lemma 18.41.3 (0FN3) (1): finality makes the lifted module
direct-image/inverse-image comparison an isomorphism. -/

section LowerShriek

/- Lemma 18.41.3 (0FN3) (2): the mate gives the corresponding lower-shriek
base-change isomorphism. -/

end LowerShriek

end RingedSite.Hom.FinalSquare
