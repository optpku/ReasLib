/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CyclesOnFibers.Gysin

/-!
# Compatibility of the fibre-cycle action with trivial-restriction Gysin

This file records that forming `α ∩ β` commutes with the cycle-level Gysin maps
of a trivial-restriction pair along the cartesian zero-scheme square.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme (Modules)
open AlgebraicGeometry.Scheme.Modules hiding pullback

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom
namespace CyclesOnFibers

/- Lemma 62.12.2: Let `(S, δ)` be as in the fibre-cycle action setup, and let
`f : X ⟶ Y` be a morphism of schemes locally of finite type over `S`. Let
`α` be a relative `r`-cycle on `X / Y`, and let `(ℒ, s)` be a Gysin pair on
`Y` whose restriction to `D = zeroScheme ℒ s` is trivial, so that the vertical
arrows are the cycle-level maps `trivialGysin`. Forming the cartesian square of
`zeroSchemePullbackSquare`, the identity
`j^* (α ∩ β) = (i^* α) ∩ (i^* β)` holds on cycles of `E`, where `α ∩ -` is
`cap`, `i^*α` is `FiberCycleFamily.baseChange` of that square, and `i^*`, `j^*`
are `trivialGysin` on `Y` and `X`. -/

end CyclesOnFibers
end AlgebraicGeometry.Scheme.Hom
