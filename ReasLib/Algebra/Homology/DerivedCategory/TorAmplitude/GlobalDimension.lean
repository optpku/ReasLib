/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude
public import ReasLib.RingTheory.WeakDimension
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tor-amplitude and dimension bounds

@stack 066P

A uniform weak-dimension bound controls the Tor-amplitude of every cohomologically bounded
derived module.  A global-dimension bound supplies the required weak-dimension instance, giving
the source-facing specialization without baking projective resolutions into the derived API.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace HasWeakDimensionLE

variable {R : Type u} [CommRing R]

/- Proof strategy: tensor `K` with an arbitrary degree-zero module, use the weak-dimension bound
to control the leftward homological spread by `d`, and retain the upper bound from `hLE`. -/

/- Proof strategy: a finite Tor-amplitude interval forces bounded cohomology by testing against
the unit module; conversely, choose cohomological bounds and apply
`HasWeakDimensionLE.hasTorAmplitudeIn`. -/

end HasWeakDimensionLE

namespace HasGlobalDimensionLE

variable {R : Type u} [CommRing R]

/- Proof strategy: take a projective resolution of `M` of length at most `d`, regard it as a
finite flat resolution, and apply the finite-flat-resolution characterization of Tor dimension. -/

/- Proof strategy: obtain the corresponding weak-dimension bound from global dimension and apply
`HasWeakDimensionLE.hasTorAmplitudeIn`. -/

/- Proof strategy: pass from global dimension to weak dimension and invoke
`HasWeakDimensionLE.hasFiniteTorDimension_iff_bounded`. -/

end HasGlobalDimensionLE

namespace CategoryTheory.DerivedCategory.HasTorAmplitudeIn

variable {R : Type u} [CommRing R]

/- Proof strategy: specialize `hK` to the degree-zero unit module, identify derived tensoring
with that unit with `K`, and transport the asserted homology vanishing across the unit
comparison. -/

end CategoryTheory.DerivedCategory.HasTorAmplitudeIn
