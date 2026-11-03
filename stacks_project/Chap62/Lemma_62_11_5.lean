/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CyclesOnFibers.ClosedSubscheme
import StacksCheckRecall

/-!
# Associated cycles of a closed-subscheme cap product

This file records that the fibre-cycle action of the associated cycle family
of a closed subscheme flat over the base recovers the associated cycle of the
scheme-theoretic fibre product with a closed subscheme of bounded support
dimension.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom
namespace CyclesOnFibers

/- The scheme-theoretic fibre product has the required dimension bound. -/

/- Lemma 62.11.5: Let `(S, δ)` and `f : X ⟶ Y` be as in the fibre-cycle action
setup, and let `Z ⊂ X` be a closed subscheme of relative dimension `≤ r` over
`Y`. Set `α = [Z/X/Y]_r` as `closedSubschemeFiberCycleFamily f Z r hZ`. Let
`W ⊂ Y` be a closed subscheme of `δ`-dimension `≤ e`. Set `β = [W]_e` as
`p.closedSubschemeCycle δ W e hW`. If `Z` is flat over `Y`, then
`α ∩ β = [Z ×_Y W]_{r + e}`, where `Z ×_Y W ⊂ X` is the closed subscheme
`Z ⊔ W.comap f`. -/

/- Evaluating `cap_closedSubschemeFiberCycleFamily` compares coefficients of
both sides at a point of `X`. -/

end CyclesOnFibers
end AlgebraicGeometry.Scheme.Hom
