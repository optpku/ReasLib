/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.ModuleSystem.BaseChange
public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.ModuleSystem.Reindex
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Base-change computations for reindexed module systems

This leaf records transport of the canonical module base-change maps under an
order-isomorphic change of stages.  It is the generic owner; finite-module
specializations use the same maps through `Module.toSystem`.
-/

@[expose] public section

open scoped TensorProduct

universe u v x y z

noncomputable section

namespace Ring.DirectLimit.Algebra.Approximation.ModuleSystem

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable {f : R →+* S} {M : Type x} [AddCommGroup M] [_root_.Module S M]

end Ring.DirectLimit.Algebra.Approximation.ModuleSystem
