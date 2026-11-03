/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.Algebra.Homology.CochainComplex.Bounded.Map
public import ReasLib.Algebra.Module.Flat.Relative
public import ReasLib.Algebra.Homology.CochainComplex.Cokernel.Restriction
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise.Restriction
public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude.FlatCokernel
public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude.Relative
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative flat boundary cokernels

The ring-homomorphism statements are the canonical relative owners.  Their conclusions use
`Module.FlatAlong`, while the algebra versions are thin specializations along `algebraMap`; the
explicit restricted-module presentation is available through the termwise and cokernel
restriction comparisons when a categorical proof needs it.
@stack 0653
@stack 0E1U
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace CategoryTheory.DerivedCategory.FlatCokernel

variable {R A : Type u} [CommRing R] [CommRing A]

/- Proof strategy: apply `ofTorAmplitudeGE_cokernel` to `E.restrictScalarsAlong sigma`, using
`Functor.mapDerivedCategoryFactors` to transport the Tor bound and degreewise restriction to
transport boundedness.  Then identify the restricted action with `Module.FlatAlong`. -/

/- Proof strategy: obtain relative flatness of `E.differentialCokernel a` from
`ofTorAmplitudeGEAlong_cokernel`, then transport it across `E.opcyclesIsoCokernel a` and the
restriction-of-scalars comparison for opcycles. -/

/- Proof strategy: extract `HasTorAmplitudeGEAlong sigma a` from `hTor` and apply
`ofTorAmplitudeGEAlong_cokernel`. -/

/- Proof strategy: extract `HasTorAmplitudeGEAlong sigma a` from `hTor` and apply
`ofTorAmplitudeGEAlong`. -/

/- Proof strategy: specialize `ofTorAmplitudeGEAlong_cokernel` to `algebraMap R A`. -/

/- Proof strategy: specialize `ofTorAmplitudeGEAlong` to `algebraMap R A`. -/

/- Proof strategy: specialize `ofTorAmplitudeInAlong_cokernel` to `algebraMap R A`. -/

/- Proof strategy: specialize `ofTorAmplitudeInAlong` to `algebraMap R A`. -/

end CategoryTheory.DerivedCategory.FlatCokernel
