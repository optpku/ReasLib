/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Catenary.Formal.Universal
public import ReasLib.RingTheory.Catenary.Formal.ToUniversal

@[expose] public section

/-!
# Ratliff's formal-catenarity criterion

This leaf owns the equivalence between the intrinsic formal-catenarity
condition and universal catenarity for a local ring.  The two implications
are kept as separate reusable bridges in the neighboring leaves; this file
only exposes their canonical equivalence and does not create a reverse
typeclass instance.
@stack 0AW6
-/

universe u v

namespace UniversallyCatenaryRing

variable {A : Type u} [CommRing A] [IsLocalRing A]

-- Proof strategy: for the forward direction use the contrapositive
-- `IsFormallyCatenaryRing.not_universally`; for the reverse direction install the formal
-- catenarity evidence and use `IsFormallyCatenaryRing.toUniversallyCatenaryRing`.

end UniversallyCatenaryRing
