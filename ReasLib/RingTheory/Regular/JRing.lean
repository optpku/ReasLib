/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Finiteness.Basic
public import ReasLib.RingTheory.Spectrum.Prime.RegularLocus
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# J-rings

@stack 07P7

The three `J` conditions are owner classes.  In particular, `IsJ2Ring` records Noetherianity and
does not register its finite-type projection as an instance: the target algebra does not determine
the hidden base ring.
-/

open PrimeSpectrum
open scoped PrimeSpectrum

universe u v

/-- A ring is `J-0` when it is Noetherian and its regular locus contains a nonempty open set. -/
@[stacks 07P7 "(1), J-0 rings"]
class IsJ0Ring (R : Type u) [CommRing R] : Prop extends IsNoetherianRing R where
  /-- A nonempty open subset contained in the regular locus. -/
  exists_nonempty_open_subset_regularLocus :
    ∃ U : Set (PrimeSpectrum R), IsOpen U ∧ U.Nonempty ∧ U ⊆ Reg(Spec R)

namespace IsJ0Ring

end IsJ0Ring

/-- A ring is `J-1` when it is Noetherian and its regular locus is open. -/
@[stacks 07P7 "(2), J-1 rings"]
class IsJ1Ring (R : Type u) [CommRing R] : Prop extends IsNoetherianRing R where
  /-- Openness of the regular locus. -/
  regularLocus_isOpen : IsOpen (Reg(Spec R))

/-- A ring is `J-2` when it is Noetherian and every finite type algebra over it is `J-1`. -/
@[stacks 07P7 "(3), J-2 rings"]
class IsJ2Ring (R : Type u) [CommRing R] : Prop extends IsNoetherianRing R where
  /-- Every finite type algebra over the base ring is `J-1`. -/
  isJ1Ring_of_finiteType {A : Type v} [CommRing A] [Algebra R A]
      [Algebra.FiniteType R A] : IsJ1Ring A

