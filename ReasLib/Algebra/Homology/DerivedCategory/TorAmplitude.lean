/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.TorAmplitude
import Mathlib.Tactic.CrossRefAttribute

/-!
# Tor-amplitude of derived module complexes

The generic owner is `CategoryTheory.DerivedCategory.DerivedTensor`.  This file is the thin
`ModuleCat` specialization: it preserves the explicit base-ring spelling used in algebra while
sharing the actual predicates and their general API with ringed spaces and other monoidal abelian
categories.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory

variable (R : Type u) [CommRing R]

/- Proof strategy: specialize
`DerivedTensor.hasFiniteTorDimension_iff` to `C := ModuleCat R`. -/

/- Proof strategy: apply the generic
`DerivedTensor.HasTorAmplitudeIn.hasFiniteTorDimension` constructor. -/

/- Proof strategy: apply the generic lower-bound projection
`DerivedTensor.HasTorAmplitudeIn.hasTorAmplitudeGE`. -/

/- Proof strategy: apply the generic upper-bound projection
`DerivedTensor.HasTorAmplitudeIn.hasTorAmplitudeLE`. -/

/- Proof strategy: specialize the generic lower-support criterion to `ModuleCat R`, then use
`DerivedCategory.isGE_iff` to express the result through homology vanishing. -/

/- Proof strategy: specialize the generic upper-support criterion to `ModuleCat R`, then use
`DerivedCategory.isLE_iff` to express the result through homology vanishing. -/

end CategoryTheory.DerivedCategory

namespace CategoryTheory.ModuleCat

variable (R : Type u) [CommRing R]

end CategoryTheory.ModuleCat

namespace CategoryTheory.DerivedCategory

variable (R : Type u) [CommRing R]

/- Proof strategy: choose common Tor-amplitude bounds for the finitely many nonzero terms, then
propagate them through the bounded complex by the triangulated Tor-amplitude API. -/

end CategoryTheory.DerivedCategory
