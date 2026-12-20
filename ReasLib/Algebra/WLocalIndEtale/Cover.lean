/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import ReasLib.RingTheory.Henselian.StrictHenselian
public import ReasLib.RingTheory.RingHom.IndEtale.Basic
public import ReasLib.Topology.WLocal
public import ReasLib.Algebra.WLocalHull.AlongClosed
public import Mathlib.CategoryTheory.Functor.OfSequence
public import ReasLib.Algebra.IndEtaleEnvelope.Envelope
public import ReasLib.RingTheory.Etale.Retraction

/-!
# W-local faithfully flat ind-étale covers

The cover of a commutative ring `A` obtained by w-localizing, iterating the
ind-étale envelope, and specializing along the closed-points ideal of the
w-localization.
-/

@[expose] public section

universe u

open Algebra.WLocalHull Algebra.IndEtaleEnvelope

namespace Algebra.WLocalIndEtale

/-- The vanishing ideal of the closed points of `PrimeSpectrum R`. -/
noncomputable def closedPointsIdeal (R : Type u) [CommRing R] : Ideal R :=
  PrimeSpectrum.vanishingIdeal (closedPoints (PrimeSpectrum R))

/-- On a w-local affine spectrum, the zero locus of `closedPointsIdeal R` is the
set of closed points. -/
theorem zeroLocus_closedPointsIdeal (R : Type u) [CommRing R]
    [WLocalSpace (PrimeSpectrum R)] :
    PrimeSpectrum.zeroLocus (closedPointsIdeal R : Set R) =
      closedPoints (PrimeSpectrum R) := by
  rw [closedPointsIdeal, PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
    WLocalSpace.isClosed_closedPoints.closure_eq]

end Algebra.WLocalIndEtale
