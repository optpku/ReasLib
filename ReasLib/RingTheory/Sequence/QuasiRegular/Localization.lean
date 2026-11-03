/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import ReasLib.Algebra.Module.LocalizedModule.Kernel
public import ReasLib.RingTheory.Sequence.QuasiRegular.Finite

/-!
# Localization of Quasi-Regular Sequences

@stack 061Q

The core API identifies localized quasi-regularity with vanishing of the
localized comparison kernel.  The finite Noetherian specialization then
spreads quasi-regularity from a prime localization to one principal open.
-/

@[expose] public section

universe u v

namespace RingTheory.Sequence.IsQuasiRegular

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end RingTheory.Sequence.IsQuasiRegular
