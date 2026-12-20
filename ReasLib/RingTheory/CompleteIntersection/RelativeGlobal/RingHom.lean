/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.Basic
public import ReasLib.RingTheory.RingHom.AtPrime

@[expose] public section

/-!
# Relative Global Complete Intersections of Ring Homomorphisms

This leaf presents `Algebra.IsRelativeGlobalCompleteIntersection` at the
intrinsic `RingHom` layer.  The pointwise form records the existence of a
principal-open relative-global-complete-intersection neighbourhood.

@stack 00SP
@stack 00SY
-/

universe u v

namespace RingHom

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

/-- A ring homomorphism is a relative global complete intersection when its
canonical algebra structure has that property. -/
@[stacks 00SP "relative global complete intersection ring homomorphism",
  algebraize RingHom.IsRelativeGlobalCompleteIntersection.toAlgebra]
def IsRelativeGlobalCompleteIntersection (f : R →+* S) : Prop :=
  @Algebra.IsRelativeGlobalCompleteIntersection R S _ _ f.toAlgebra

namespace IsRelativeGlobalCompleteIntersection

end IsRelativeGlobalCompleteIntersection

namespace IsRelativeGlobalCompleteIntersection

/-- A ring homomorphism is relative globally a complete intersection at a target
prime when it is a relative global complete intersection on some principal-open
neighbourhood of that prime. -/
@[stacks 00SY "relative global complete intersection at a prime"]
def AtPrime (f : R →+* S) (q : PrimeSpectrum S) : Prop :=
  RingHom.AtPrime (fun g ↦ g.IsRelativeGlobalCompleteIntersection) f q

namespace AtPrime

end AtPrime

end IsRelativeGlobalCompleteIntersection

end RingHom
