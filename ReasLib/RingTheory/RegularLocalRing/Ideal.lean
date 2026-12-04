/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Depth
public import ReasLib.RingTheory.UniqueFactorizationDomain.RegularLocal

/-!
# Ideals in regular local rings

This module re-exports module depth with respect to an ideal, defined using the lengths of
regular sequences in that ideal. It also re-exports the development on unique factorization
in regular local rings.
-/

@[expose] public section

universe u

namespace IsRegularLocalRing

variable {A : Type u} [CommRing A] [IsRegularLocalRing A]

end IsRegularLocalRing
