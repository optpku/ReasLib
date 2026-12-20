/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Measure.BoundedlyFinite
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Algebra.Support

/-!
# Integrability for boundedly finite measures

The nonzero set of a measurable, compactly supported real function is
measurable and lies in its compact topological support. It therefore has
finite measure under a boundedly finite measure on a pseudometric space.
If the function has bounded range, this also gives integrability.
-/

public section

open MeasureTheory Set
open scoped ENNReal Topology

universe u

variable {E : Type u}

/-- A boundedly finite measure has finite mass on the ordinary support of a measurable,
compactly supported real-valued function. -/
theorem BoundedlyFiniteMeasure.measure_support_lt_top [PseudoMetricSpace E]
    [MeasurableSpace E] (μ : BoundedlyFiniteMeasure E) {f : E → ℝ}
    (hf_measurable : Measurable f) (hf_compact : HasCompactSupport f) :
    (μ : Measure E) (Function.support f) < ∞ := by
  -- The ordinary support is measurable and lies inside the compact topological support.
  exact μ.lt_top_of_isBounded (measurableSet_support hf_measurable)
    (hf_compact.isCompact.isBounded.subset (subset_tsupport f))

/-- Every bounded measurable real-valued function with compact support is integrable against a
boundedly finite measure. -/
theorem integrable_of_measurable_isBounded_range_hasCompactSupport
    [PseudoMetricSpace E] [MeasurableSpace E]
    (μ : BoundedlyFiniteMeasure E) {f : E → ℝ} (hf_measurable : Measurable f)
    (hf_bdd : Bornology.IsBounded (range f)) (hf_compact : HasCompactSupport f) :
    Integrable f (μ : Measure E) := by
  -- Bounded finiteness gives finite mass on the support, and the range bound controls the norm.
  have h_support_finite := μ.measure_support_lt_top hf_measurable hf_compact
  obtain ⟨C, hC_range⟩ := hf_bdd.exists_norm_le
  have hC : ∀ x, ‖f x‖ ≤ C := fun x ↦ hC_range _ (mem_range_self x)
  have h_support_integrable : IntegrableOn f (Function.support f) (μ : Measure E) :=
    Measure.integrableOn_of_bounded h_support_finite.ne
      hf_measurable.aestronglyMeasurable (ae_of_all _ hC)
  -- Outside the ordinary support the function vanishes.
  exact
    (integrableOn_iff_integrable_of_support_subset
      (subset_rfl : Function.support f ⊆ Function.support f)).mp
      h_support_integrable
