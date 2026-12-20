/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.Forget
public import Mathlib.RingTheory.DividedPowers.DPMorphism
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Bundled divided power rings

`DividedPowerRing` packages a commutative ring, a distinguished ideal, and a divided
power structure on that ideal. A bundled divided power ring coerces to its underlying
type, on which it carries the original commutative ring structure. The constructor
`DividedPowerRing.of` bundles these data from an unbundled ring and ideal.
-/

@[expose] public section

open CategoryTheory
open DividedPowers

universe u

/-- A divided power ring is a commutative ring equipped with an ideal carrying divided powers. -/
@[stacks 07GU "bundled divided-power rings"]
def DividedPowerRing :=
  Σ ring : CommRingCat.{u}, Σ ideal : Ideal ring, DividedPowers ideal

/-- The underlying carrier of a divided power ring. -/
def DividedPowerRing.carrier (ring : DividedPowerRing.{u}) : Type u :=
  ring.1

/-- The commutative ring structure on the carrier of a divided power ring. -/
instance DividedPowerRing.commRing (ring : DividedPowerRing.{u}) : CommRing ring.carrier :=
  ring.1.commRing

/-- A bundled divided power ring coerces to its underlying carrier type. -/
instance : CoeSort DividedPowerRing (Type u) := ⟨DividedPowerRing.carrier⟩

/-- The distinguished ideal of a divided power ring. -/
def DividedPowerRing.ideal (ring : DividedPowerRing.{u}) : Ideal ring :=
  ring.2.1

/-- The divided power structure on the distinguished ideal of a divided power ring. -/
def DividedPowerRing.dividedPowers (ring : DividedPowerRing.{u}) : DividedPowers ring.ideal :=
  ring.2.2

namespace DividedPowers.DPMorphism

end DividedPowers.DPMorphism

namespace DividedPowerRing

/-- The bundled divided power ring attached to a commutative ring equipped with divided powers on
an ideal. -/
abbrev of (A : Type u) [CommRing A] (I : Ideal A) (hI : DividedPowers I) : DividedPowerRing :=
  ⟨CommRingCat.of A, I, hI⟩

namespace Implementation

end Implementation

namespace Implementation

end Implementation

namespace Implementation

end Implementation

end DividedPowerRing
