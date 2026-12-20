/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology

/-!
# I-adic topology on modules

`Module.IsAdic I M` means the topology on an `R`-module `M` equals the `I`-adic
topology `I.adicModuleTopology M`. This is the module-level analogue of `IsAdic`.
-/

@[expose] public section

universe u v

open scoped Topology

namespace Module

variable {R : Type u} [CommRing R]

/-- The topology on an `R`-module is `I`-adic when it equals `I.adicModuleTopology`. -/
def IsAdic (I : Ideal R) (M : Type v)
    [AddCommGroup M] [Module R M] [H : TopologicalSpace M] : Prop :=
  H = I.adicModuleTopology M

namespace IsAdic

variable {I : Ideal R} {M : Type v}
variable [AddCommGroup M] [Module R M] [TopologicalSpace M]

end IsAdic

end Module
