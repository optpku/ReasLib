/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.CompleteIntersection.Basic
public import ReasLib.RingTheory.RingHom.Quotient
public import ReasLib.RingTheory.RingHom.Fiber.Map
public import ReasLib.RingTheory.RingHom.TorDimension

/-!
# Regular-sequence quotients of flat local maps

This file packages the regular-sequence criterion for quotients of a flat local
map at the `RingHom` level. The source and target rings may live in different
universes.
-/

@[expose] public section

open IsLocalRing

universe u v

namespace RingHom.RegularSequenceQuotient

/-- Eventual vanishing of the Tor groups of `S / J` with the residue field of
the source, viewed over `R / I`. The inequality witnessing that the residue
field is an `R / I`-module is kept internal to the proposition. -/
@[stacks 09PX "residue-field Tor condition"]
def ResidueTorEventuallyIsZero {R : Type u} {S : Type v}
    [CommRing R] [CommRing S] [IsLocalRing R]
    (f : R →+* S) (I : Ideal R) (J : Ideal S) (hIJ : I.map f ≤ J) : Prop :=
  ∃ hI : I ≤ maximalIdeal R,
    CategoryTheory.ModuleCat.Tor.EventuallyIsZero
      (f.quotientByIdeals I J hIJ).uliftMax.targetModule
      ((Ideal.Quotient.factor hI).ulift.{max u v, max u v}).targetModule

end RingHom.RegularSequenceQuotient
