/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.FlatRepresentative.LowerBounded
import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude.FlatCokernel
import Mathlib.Tactic.CrossRefAttribute

/-!
# Lower-bounded flat representatives and Tor-amplitude

This file identifies the lower Tor-amplitude predicate for derived modules with the reusable
lower-bounded K-flat representative predicate.

@stack 0654
@stack 0BYL
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory

variable {R : Type u} [CommRing R]

/- Proof strategy: for the forward direction, choose a bounded-above flat resolution supported
above `b` and truncate at `a`, using `FlatCokernel.ofTorAmplitudeIn_cokernel` at the cutoff.  For
the reverse direction, bounded termwise-flat complexes are K-flat, so their ordinary tensor
complexes compute the derived tensor and have no terms outside `[a, b]`. -/

/- Proof strategy: apply the forward implication of
`hasTorAmplitudeIn_iff_hasFlatRepresentativeIn`. -/

/- Proof strategy: apply the reverse implication of
`hasTorAmplitudeIn_iff_hasFlatRepresentativeIn`. -/

/- Proof strategy: choose a termwise-flat K-flat representative, use lower Tor-amplitude to make
the cutoff cokernel flat, and pass to the smart lower truncation for the forward direction.  For
the reverse direction, compute derived tensor with the chosen K-flat representative and use its
strict support in degrees `≥ a`. -/

/- Proof strategy: apply the forward implication of
`hasTorAmplitudeGE_iff_hasFlatRepresentativeGE`. -/

/- Proof strategy: apply the reverse implication of
`hasTorAmplitudeGE_iff_hasFlatRepresentativeGE`. -/

end CategoryTheory.DerivedCategory
