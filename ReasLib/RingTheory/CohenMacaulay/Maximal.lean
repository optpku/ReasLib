/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.CohenMacaulay.Module

@[expose] public section

/-!
# Maximal Cohen-Macaulay Modules

The local maximal Cohen-Macaulay condition and its bridge to ordinary Cohen-Macaulayness.

@stack 00NF
-/

universe u v

open IsLocalRing

section

variable (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable (M : Type v) [AddCommGroup M] [Module R M]

namespace Module

/-- Definition 10.103.8: a finite `R`-module over a Noetherian local ring is maximal
Cohen-Macaulay when its depth equals the Krull dimension of `R`. -/
@[stacks 00NF]
class MaximalCohenMacaulay (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type v) [AddCommGroup M] [Module R M] : Prop extends Module.Finite R M where
  depth_eq_ringKrullDim : .some (moduleDepth R M) = ringKrullDim R

namespace MaximalCohenMacaulay

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end MaximalCohenMacaulay

end Module

end
