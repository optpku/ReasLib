/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Restrict

/-!
# Measurable functions on subsets of Euclidean space

Facts about preimages of subsets of a finite-dimensional Euclidean space under functions
defined on a subset of that space, relating continuity and Lebesgue null-measurability.
-/

namespace MeasureTheory

/-- If a subset `Ω` of a finite-dimensional Euclidean space is null-measurable and a function
`f : Ω → EuclideanSpace ℝ (Fin m)` is continuous for the subspace topology on `Ω`, then for
every measurable set `B` in the codomain, the set `Subtype.val '' (f ⁻¹' B)` in the ambient
space is null-measurable. -/
public theorem continuous_preimage_borel_nullMeasurable
    {n m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasureTheory.NullMeasurableSet Ω
      (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))))
    {f : Ω → EuclideanSpace ℝ (Fin m)} (hf : Continuous f) :
    ∀ B : Set (EuclideanSpace ℝ (Fin m)), MeasurableSet B →
      MeasureTheory.NullMeasurableSet (Subtype.val '' (f ⁻¹' B))
        (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin n))) := by
  intro B hB
  exact MeasureTheory.Measure.MeasurableSet.nullMeasurableSet_subtype_coe hΩ
    (hf.measurable hB)

end MeasureTheory
