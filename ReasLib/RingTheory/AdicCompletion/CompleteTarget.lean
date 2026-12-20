/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.AdicCompletion.Exactness
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Maps from adic completions to complete module targets

@stack 0BNG

This leaf records the module-level comparison map from an adic completion to
an already complete target.  It is independent of local-ring, finiteness, and
presentation hypotheses.  The nilpotent-target completeness criterion is kept
separate from the map so applications can supply any available completeness
instance.
-/

noncomputable section

universe u v w x

namespace IsAdicComplete

variable {R : Type u} [CommRing R]
variable {Q : Type v} [AddCommGroup Q] [Module R Q]

end IsAdicComplete

namespace AdicCompletion

variable {R : Type u} [CommRing R]
variable {M : Type v} {N : Type w} {Q : Type x}
variable [AddCommGroup M] [Module R M]
variable [AddCommGroup N] [Module R N]
variable [AddCommGroup Q] [Module R Q]

/-- Tag `0BNG`: the map from the `I`-adic completion of `N` to an `I`-adically complete target
induced by `g : N →ₗ[R] Q`. -/
@[stacks 0BNG "adic completion to a complete target"]
noncomputable def mapToComplete (I : Ideal R) (g : N →ₗ[R] Q) [IsAdicComplete I Q] :
    AdicCompletion I N →ₗ[R] Q :=
  ((ofLinearEquiv I Q).symm : AdicCompletion I Q →ₗ[R] Q).comp
    ((map I g).restrictScalars R)

end AdicCompletion
