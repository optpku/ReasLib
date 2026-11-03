/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.Length
public import ReasLib.RingTheory.Ideal.HilbertSamuel
public import ReasLib.RingTheory.Ideal.OfDefinition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Hilbert--Samuel comparison under a change of ideal of definition

@stack 00K7

The core statements use positive naturals as the index and reindexing factor.
This removes the source-level side condition `1 ≤ n` from downstream uses while
retaining an eventual `ℕ` form for filter arguments.
-/

@[expose] public section

open Filter

universe u v

namespace Ideal.HilbertSamuel

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Ideal.HilbertSamuel
