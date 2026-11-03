/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor

/-!
# Tor-amplitude in a monoidal derived category

@stack 08FZ

This file defines Tor-amplitude using the canonical fixed-right derived tensor construction.
The definition applies to every monoidal abelian category for which unbounded derived tensoring
is available; module categories and module sheaves are specializations of this owner.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open ComplexShape
open scoped CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u v w

namespace CategoryTheory.DerivedCategory.DerivedTensor

section

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
variable [MonoidalCategory C] [MonoidalPreadditive C]
variable [∀ (K L : CochainComplex C ℤ),
  HomologicalComplex.HasMapBifunctor K L (curriedTensor C) (up ℤ)]

/- Proof strategy: unfold `HasTorAmplitudeIn`, `torAmplitudeIn`, and membership in the infimum of
two object properties. -/

/- Proof strategy: combine `hasTorAmplitudeIn_iff` with the t-structure characterizations of
`IsGE` and `IsLE`; outside `Set.Icc a b`, one of the two homology-vanishing conditions applies. -/

/- Proof strategy: apply the forward implication of `hasTorAmplitudeIn_iff` and take its first
component. -/

/- Proof strategy: apply the forward implication of `hasTorAmplitudeIn_iff` and take its second
component. -/

/- Proof strategy: evaluate `hK.hasTorAmplitudeGE` at the test object `M`. -/

/- Proof strategy: evaluate `hK.hasTorAmplitudeLE` at the test object `M`. -/

/- Proof strategy: evaluate `hK` on every test object and use monotonicity of the t-structure
lower bound along `ha`. -/

/- Proof strategy: evaluate `hK` on every test object and use monotonicity of the t-structure
upper bound along `hb`. -/

/- Proof strategy: project the lower and upper bounds, apply their two monotonicity theorems,
and recombine them through `hasTorAmplitudeIn_iff`. -/

/- Proof strategy: map `e` through every fixed-right derived tensor functor and transport `IsGE`
across the resulting isomorphism. -/

/- Proof strategy: map `e` through every fixed-right derived tensor functor and transport `IsLE`
across the resulting isomorphism. -/

/- Proof strategy: transport the lower and upper projections of `hK` with
`HasTorAmplitudeGE.ofIso` and `HasTorAmplitudeLE.ofIso`, then recombine them. -/

/- Proof strategy: unfold `HasFiniteTorDimension` and `finiteTorDimension`, then rewrite
membership in the two indexed suprema as existence of the two endpoints. -/

/- Proof strategy: apply `hasFiniteTorDimension_iff` and use `a`, `b`, and `hK` as the
witnesses. -/

/- Proof strategy: extract an interval witnessing `hK`, transport it with
`HasTorAmplitudeIn.ofIso`, and repackage the interval for `L`. -/

/- Proof strategy: unfold `HasTorDimensionLE` and `torDimensionLE`. -/

/- Proof strategy: rewrite both predicates with `hasTorDimensionLE_iff`, enlarge the lower
endpoint from `-d` to `-e` using `HasTorAmplitudeIn.mono`, and keep the upper endpoint zero. -/

/- Proof strategy: map `e` with the degree-zero single functor, transport the resulting interval
using `HasTorAmplitudeIn.ofIso`, and rewrite with `hasTorDimensionLE_iff`. -/

/- Proof strategy: package `HasTorDimensionLE.ofIso` as the object property's `of_iso` field. -/

/- Proof strategy: package `HasTorAmplitudeGE.ofIso` as the object property's `of_iso` field. -/

/- Proof strategy: package `HasTorAmplitudeLE.ofIso` as the object property's `of_iso` field. -/

end

end CategoryTheory.DerivedCategory.DerivedTensor
