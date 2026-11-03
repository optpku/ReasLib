/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude
public import ReasLib.CategoryTheory.DerivedCategory.Bounded.Homology
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.TorAmplitude.Shift
public import ReasLib.CategoryTheory.DerivedCategory.Truncation.Homology
public import ReasLib.CategoryTheory.DerivedCategory.TruncationSplitting
import ReasLib.CategoryTheory.DerivedCategory.Monoidal.TorAmplitude.Triangulated

/-!
# Tor-amplitude from bounded cohomology

@stack 066I

For a bounded derived module object, a uniform Tor-amplitude bound on the intrinsically shifted
cohomology objects gives the same bound on the original object.  The shifted formulation records
the source intervals `[a - i, b - i]` without exposing a choice of bounded complex.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory

variable {R : Type u} [CommRing R]

/- Proof strategy: identify the degree-`i` single object with the degree-zero single shifted by
`-i`, then apply `DerivedTensor.hasTorAmplitudeIn_shift_iff`. -/

/- Proof strategy: induct on `n` with canonical truncation triangles; at each step use the
shifted cohomology hypothesis and the triangulated two-out-of-three API. -/

/- Proof strategy: obtain finite lower and upper bounds from `K.property`, then invoke
`of_isGE_isLE_of_shiftedCohomology`. -/

/- Proof strategy: convert each hypothesis with `hasTorAmplitudeIn_single_iff`, identify the
resulting degree-`i` single object with `ShiftedCohomology.family`, and apply
`of_bounded_of_shiftedCohomology`. -/

/- Proof strategy: only finitely many cohomology objects are nonzero; choose a common interval
from their finite Tor dimensions, translate it with `hasTorAmplitudeIn_single_iff`, and apply
`of_bounded_of_shiftedCohomology`. -/

end CategoryTheory.DerivedCategory
