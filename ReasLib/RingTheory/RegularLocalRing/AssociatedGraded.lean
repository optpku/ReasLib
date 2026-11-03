/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.AssociatedGraded.Presentation
public import ReasLib.RingTheory.RegularLocalRing.Parameters

/-!
# Associated Graded Rings of Regular Local Rings

This file owns the polynomial presentation of the associated graded ring of a
regular local ring.  The parameterized statement records the images of the
variables; the dimension-only statement is the canonical downstream entry
point.

@stack 00NO
-/

@[expose] public section

noncomputable section

universe u

open IsLocalRing

namespace IsLocalRing.IsRegularSystemOfParameters

variable {R : Type u} [CommRing R] [IsRegularLocalRing R]

end IsLocalRing.IsRegularSystemOfParameters

namespace IsRegularLocalRing

variable {R : Type u} [CommRing R] [IsRegularLocalRing R]

end IsRegularLocalRing
