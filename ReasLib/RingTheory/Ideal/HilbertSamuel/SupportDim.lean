/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.KrullDimension.Module
public import ReasLib.RingTheory.Ideal.HilbertSamuel.Degree
import Mathlib.Tactic.CrossRefAttribute

/-!
# Hilbert--Samuel degree and module support dimension

@stack 00KQ
@stack 00L8

This file owns the reusable bridges from the Hilbert--Samuel degree to the
dimension of a module and from an ambient ring to a quotient ring.  The
source-facing chapter statements are specializations of these interfaces;
the shared statements deliberately expose the canonical `degree` and
`Module.supportDim` owners.
-/

@[expose] public section

universe u v

namespace Ideal.HilbertSamuel

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]

end Ideal.HilbertSamuel
