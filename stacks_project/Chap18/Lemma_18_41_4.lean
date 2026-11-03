/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.BaseChange
import StacksCheckRecall

/-!
# Lemma 18.41.4

Compatibility facade for module base change from direct-image presentations of the two vertical
pullbacks. A `PullbackPresentation` abstracts the module-level consequence supplied by the
continuous/cocontinuous site presentation and inverse-image structure-sheaf condition; it is not
an equivalent encoding of that geometric input. The equality of composite ringed-site morphisms
retains the structure-ring compatibility omitted by a bare square of underlying functors.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u₀ v₀ u₁ v₁ u₂ v₂ u₃ v₃ w z

namespace RingedSite.Hom.PullbackPresentation

/- Lemma 18.41.4 (0FN4) (1): module direct image commutes with the two presented vertical
inverse images. -/

/- The canonical comparison map underlying clause (1). -/

section LowerShriek

/- Lemma 18.41.4 (0FN4) (2): taking the mate gives lower-shriek/inverse-image base change. -/

end LowerShriek

end RingedSite.Hom.PullbackPresentation
