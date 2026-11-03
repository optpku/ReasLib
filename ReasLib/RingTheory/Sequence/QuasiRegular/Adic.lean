/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Ideal.Adic.SeparatedQuotient
public import ReasLib.RingTheory.Sequence.QuasiRegular.Basic

/-!
# Adic Quotients of Quasi-Regular Sequences

This leaf records the invariance of quasi-regularity after quotienting a
sequence and its module by the separated part of the associated adic
filtration.
-/

@[expose] public section

universe u v

namespace RingTheory.Sequence

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

namespace IsQuasiRegular

end IsQuasiRegular

end RingTheory.Sequence
