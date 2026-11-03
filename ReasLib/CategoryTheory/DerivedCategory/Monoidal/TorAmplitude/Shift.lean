/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.Shift
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.TorAmplitude

/-!
# Shifts and Tor-amplitude

@stack 08G2

Cohomological shift translates both endpoints of a Tor-amplitude interval.  In particular,
finite Tor dimension is stable under every integral shift.
-/

@[expose] public section

open CategoryTheory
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

/- Proof strategy: apply the t-structure identity for `IsGE` under cohomological shift to every
degree-zero tensor test, using the shift compatibility of fixed-right derived tensor. -/

/- Proof strategy: apply the t-structure identity for `IsLE` under cohomological shift to every
degree-zero tensor test, using the shift compatibility of fixed-right derived tensor. -/

/- Proof strategy: combine `hasTorAmplitudeGE_shift_iff` and `hasTorAmplitudeLE_shift_iff` through
`hasTorAmplitudeIn_iff`. -/

/- Proof strategy: unfold finite Tor dimension as existence of an interval and translate its two
endpoints with `hasTorAmplitudeIn_shift_iff`; use the inverse shift for the converse. -/

/- Proof strategy: package `hasFiniteTorDimension_shift_iff` as the required object-property
shift-stability instance. -/

end

end CategoryTheory.DerivedCategory.DerivedTensor
