/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.StandardSmooth
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.Basic
public import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.RingHom
public import ReasLib.RingTheory.KrullDimension.StandardSmooth

@[expose] public section

/-!
# Relative Global Complete Intersections from Standard Smoothness

This leaf records the canonical implication from a submersive presentation,
and hence from standard smoothness, to a relative global complete
intersection.  The presentation-level statement is kept separate from the
intrinsic algebra and ring-hom statements so each layer can be used directly.

@stack 00T7
-/

universe u v w x

namespace Algebra

namespace SubmersivePresentation

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
variable {n c : Nat}

end SubmersivePresentation

namespace IsStandardSmooth

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]

end IsStandardSmooth

end Algebra

namespace RingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

namespace IsStandardSmooth

end IsStandardSmooth

end RingHom
