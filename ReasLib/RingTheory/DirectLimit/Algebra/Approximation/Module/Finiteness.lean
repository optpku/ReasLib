/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.FiniteType.Finiteness
public import ReasLib.RingTheory.DirectLimit.Algebra.Approximation.Module.Core
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Module finiteness of directed approximations

This leaf contains the finiteness consequences for the stage modules of a
finite-type approximation.  The finite-to-finite-presentation bridge uses the
Noetherian target-stage theorem from `FiniteType.Finiteness`; it is not an
assertion about finite modules over arbitrary rings.
-/

@[expose] public section

universe u v x

namespace Ring.DirectLimit.Algebra.Approximation.Module

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable {f : R →+* S} {M : Type x} [AddCommGroup M] [_root_.Module S M]

end Ring.DirectLimit.Algebra.Approximation.Module
