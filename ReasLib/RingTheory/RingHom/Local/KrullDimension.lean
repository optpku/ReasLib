/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.KrullDimension.Fiber
public import ReasLib.RingTheory.RingHom.Local.Surjective

@[expose] public section

/-!
# Krull Dimension of a Localized Surjective Presentation

This leaf compares the local source ring of a surjective ring homomorphism
with its quotient by the localized kernel.  It is phrased using the intrinsic
prime height defect rather than a chosen polynomial presentation.
-/

universe u v

namespace RingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

end RingHom
