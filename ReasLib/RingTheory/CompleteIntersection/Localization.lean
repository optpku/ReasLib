/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CompleteIntersection.Local

@[expose] public section

/-!
# Localization of Complete Intersection Local Rings

This module records the prime-local stability of the complete-intersection local-ring property.
-/

universe u

namespace IsCompleteIntersectionLocalRing

variable {A : Type u} [CommRing A] [IsCompleteIntersectionLocalRing A]

end IsCompleteIntersectionLocalRing

namespace IsLocalCompleteIntersectionRing

variable {A : Type u} [CommRing A]

section Noetherian

variable [IsNoetherianRing A]

end Noetherian

section Noetherian

variable [IsNoetherianRing A]

end Noetherian

end IsLocalCompleteIntersectionRing
