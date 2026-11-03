/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Smooth.AtPrime
public import ReasLib.Data.Set.PowersetCard.Fin
public import ReasLib.RingTheory.Smooth.Standard.Element.Selected

/-!
# Standard neighborhoods of smooth points

This leaf expresses smoothness at a prime by elementary and strict standard
principal neighborhoods.
-/

@[expose] public section

universe u v

namespace Algebra

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A]

namespace SmoothAtPrime

variable [FinitePresentation R A]

end SmoothAtPrime

end Algebra
