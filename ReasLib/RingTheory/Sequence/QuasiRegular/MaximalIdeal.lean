/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Sequence.QuasiRegular.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Quasi-regular sequences in a local maximal ideal

Over a Noetherian local ring, a quasi-regular sequence contained in the maximal ideal is
regular on every nonzero finite module.
-/

@[expose] public section

universe u v

namespace RingTheory.Sequence.IsQuasiRegular

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
variable {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]

end RingTheory.Sequence.IsQuasiRegular
