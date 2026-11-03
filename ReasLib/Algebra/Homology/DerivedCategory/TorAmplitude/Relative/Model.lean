/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RingHom.Flat
public import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude.Relative
public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise.Restriction
import ReasLib.Algebra.Homology.CochainComplex.Truncation.Module
import ReasLib.Algebra.Homology.CochainComplex.ProjectiveResolution.Flat
import ReasLib.Algebra.Homology.DerivedCategory.ProjectiveModel
import ReasLib.Algebra.Homology.DerivedCategory.Truncation
import ReasLib.Algebra.Homology.DerivedCategory.TorAmplitude.FlatCokernel.Relative
import Mathlib.Tactic.CrossRefAttribute

/-!
# Models for relative finite Tor dimension

This leaf owns the representative theorem for a derived module of finite Tor dimension over a
flat algebra.  The predicate and its ring-map restriction remain in `TorAmplitude.Relative`;
the model construction is downstream because it uses bounded-complex and flat-cokernel APIs.
@stack 0E1U
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace CategoryTheory.DerivedCategory

variable {R A : Type u} [CommRing R] [CommRing A]
variable {K : DerivedCategory (ModuleCat A)}

/- Proof strategy: transport `hTor` across `e`, use the relative flat-cokernel theorem at the
cutoff degree, and combine the smart-truncation quasi-isomorphism with bounded-above support to
obtain the displayed bounded termwise-flat model. -/

/- Proof strategy: unpack a Tor-amplitude interval, obtain an `A`-linear projective-minus model
from its upper bound, restrict termwise flatness along `σ` using `IsTermwiseFlat.along`, and cut
the model at the lower bound with `HasTorAmplitudeGEAlong.truncGE_model`. -/

/- Proof strategy: apply `HasFiniteTorDimensionAlong.exists_flat_model` to `algebraMap R A`,
using `RingHom.flat_algebraMap_iff` to supply flatness of the ring map. -/

end CategoryTheory.DerivedCategory

end
