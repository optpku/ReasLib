/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Morphism.CyclesOnFibers.Composition.Pushforward

/-!
# Compatibility of composition of fibre-cycle families with proper pushforward

This file records that forming the composite family of cycles on fibres
commutes with proper pushforward along the top of a cartesian square.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom
namespace CyclesOnFibers

/- Lemma 62.13.6: Let `i : X' ⟶ X`, `f' : X' ⟶ Y'`, `f : X ⟶ Y`, and
`g : Y' ⟶ Y` form a cartesian square of schemes locally of finite type over
`S`, with `g` proper and `r, e ≥ 0`. Let `α` be a family of `r`-cycles on the fibres of
`X / Y`, and let `β'` be a family of `e`-cycles on the fibres of `Y' / S`.
Then `FiberCycleFamily.pushforward i (hpb.w_assoc p)
(comp (FiberCycleFamily.baseChange hpb α) β')` equals
`comp α (FiberCycleFamily.pushforward g rfl β')`. The source top arrow `f`
is this `i`, the source pullback of `α` is `FiberCycleFamily.baseChange`,
and the source pushforwards are `FiberCycleFamily.pushforward`. -/

/- Evaluating `comp_pushforward` compares coefficients of both sides at a
point of the fibre of `X / S`. -/

end CyclesOnFibers
end AlgebraicGeometry.Scheme.Hom
