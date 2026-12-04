/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.Completeness.Submodule
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.List.TFAE

/-!
# Closed submodules and adic completeness

This module re-exports results on adic precompleteness of quotients and the
closedness criterion for adic completeness. A quotient of an `I`-adically
precomplete module `M` by a submodule `K` is `I`-adically complete exactly when
`K` is the intersection of the submodules `K + I^n M`. The imports also
provide Mathlib's adic topology, positive natural numbers, and list-based
equivalence of propositions.
-/

@[expose] public section

universe u v

namespace Submodule

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Submodule
