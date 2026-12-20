/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Height-one prime ideals
-/

@[expose] public section

universe u

namespace PrimeSpectrum

/-- Prime ideals of height one, bundled as points of the prime spectrum. -/
@[stacks 031T "height-one prime spectrum"]
abbrev HeightOne (R : Type u) [CommRing R] :=
  {p : PrimeSpectrum R // p.asIdeal.height = 1}

namespace HeightOne

variable {R : Type u} [CommRing R]

/-- The prime ideal underlying a height-one point. -/
@[stacks 031T "ideal underlying a height-one point"]
abbrev asIdeal (p : HeightOne R) : Ideal R :=
  p.1.asIdeal

/-- The ideal underlying a height-one point is prime. -/
instance (p : HeightOne R) : p.asIdeal.IsPrime :=
  p.1.isPrime

/-- The underlying ideal of a height-one point has height one. -/
@[simp, stacks 031T "height of a height-one point"]
theorem asIdeal_height (p : HeightOne R) : p.asIdeal.height = 1 :=
  p.2

/-- Height-one points are determined by their underlying ideals. -/
@[ext, stacks 031T "extensionality of height-one points"]
theorem ext {p q : HeightOne R} (h : p.asIdeal = q.asIdeal) : p = q :=
  Subtype.ext (PrimeSpectrum.ext h)

end HeightOne

end PrimeSpectrum

namespace IsLocalRing

end IsLocalRing
