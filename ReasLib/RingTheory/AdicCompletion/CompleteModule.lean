/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.Tactic.CrossRefAttribute

/-!
# Complete modules over an adic completion

An `I`-adically complete `R`-module carries a canonical action of the completed
ring `AdicCompletion I R`.  This file owns that concrete action, its comparison
with the ordinary module completion, and the finite-generation bridge used for
derived-complete modules over Noetherian rings.

@stack 09BA
-/

@[expose] public section

noncomputable section

universe u v

namespace IsAdicComplete

variable {R : Type u} [CommRing R]
variable {I : Ideal R} {M : Type v} [AddCommGroup M] [Module R M]

/-- The canonical `AdicCompletion I R`-module structure on an already
`I`-adically complete `R`-module, transported from `AdicCompletion I M` along
`AdicCompletion.ofLinearEquiv I M`. -/
@[implicit_reducible, stacks 09BA "canonical completed-module action"]
noncomputable def completedModule [IsAdicComplete I M] :
    Module (AdicCompletion I R) M :=
  Module.compHom M <|
    ((AdicCompletion.ofLinearEquiv I M).symm.conjRingEquiv.toRingHom).comp
      (Module.toModuleEnd R (AdicCompletion I M))

-- Local instance justification (instance diamond): use the transported action
-- only while building its API; exporting it globally would compete with
-- `AdicCompletion.module` when `M` is itself an adic completion.
attribute [local instance] completedModule

end IsAdicComplete
