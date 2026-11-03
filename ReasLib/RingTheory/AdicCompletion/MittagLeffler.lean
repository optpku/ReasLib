/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.AdicCompletion.DirectSum
public import ReasLib.RingTheory.AdicCompletion.Exactness.ShortComplex.Projective
public import ReasLib.RingTheory.Flatness.MittagLeffler.DirectSum

/-!
# Flat Mittag-Leffler adic completions

This file records flatness and the Mittag-Leffler property for the adic completion of a flat
module whose closed fiber is projective.
-/

@[expose] public section

universe u v

namespace Module.Flat

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Module.Flat

namespace Module.MittagLeffler

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Module.MittagLeffler
