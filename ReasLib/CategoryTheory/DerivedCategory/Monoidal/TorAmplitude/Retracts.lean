/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.TorAmplitude
public import ReasLib.CategoryTheory.ObjectProperty.Retract.Lattice

/-!
# Retracts of objects with bounded Tor-amplitude

@stack 08G3
@stack 066G

Tor-amplitude bounds are detected after applying functors and taking homology, so they descend
to retracts.  This leaf exposes that fact at the `ObjectProperty` level and derives the common
direct-summand interface.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open ComplexShape

noncomputable section

universe u v w

namespace CategoryTheory.DerivedCategory.DerivedTensor

section

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable [MonoidalCategory C] [MonoidalPreadditive C]
variable [∀ (K L : CochainComplex C ℤ),
  HomologicalComplex.HasMapBifunctor K L (curriedTensor C) (up ℤ)]

/- Proof strategy: fixed-right derived tensor preserves retract diagrams, and `IsGE` is stable
under retracts. -/

/- Proof strategy: fixed-right derived tensor preserves retract diagrams, and `IsLE` is stable
under retracts. -/

/- Proof strategy: apply `torAmplitudeGE_isStableUnderRetracts` to `r` and `hL`. -/

/- Proof strategy: apply `torAmplitudeLE_isStableUnderRetracts` to `r` and `hL`. -/

/- Proof strategy: project the interval into lower and upper bounds, transport each across the
retract, and recombine them. -/

/- Proof strategy: choose an interval witnessing `hL` and transport that interval across the
retract with `HasTorAmplitudeIn.ofRetract`. -/

namespace TorAmplitude

/- Proof strategy: apply `HasTorAmplitudeIn.ofRetract` to the canonical left and right biproduct
retracts. -/

/- Proof strategy: project the left component of `summands_of_biprod`. -/

/- Proof strategy: project the right component of `summands_of_biprod`. -/

end TorAmplitude

end

end CategoryTheory.DerivedCategory.DerivedTensor
