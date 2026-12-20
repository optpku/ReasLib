/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Measurability of integrals along continuous sample paths

For a real-valued process on nonnegative time, assume that evaluation at each
fixed time is measurable in the sample point and that each sample path is
continuous in time. Integrating the path over a fixed interval of nonnegative
times then gives a measurable real function of the sample point.
-/

public section

universe u

namespace MeasureTheory

variable {Ω : Type u} [MeasurableSpace Ω]

/-- For a real-valued process on nonnegative time with measurable time slices and continuous
sample paths, the sample-path interval integral between fixed nonnegative endpoints `a < b`
is a measurable function of the sample point. -/
theorem measurable_intervalIntegral_of_continuous_paths
    {X : NNReal → Ω → ℝ}
    (hX_meas : ∀ t, Measurable (X t))
    (hX_cont : ∀ ω, Continuous fun t ↦ X t ω)
    {a b : NNReal} (hab : a < b) :
    Measurable (fun ω ↦ ∫ t in (a : ℝ)..(b : ℝ), X (Real.toNNReal t) ω) := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc (a : ℝ) (b : ℝ))
  have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab.le
  have h_cont : ∀ ω, Continuous fun t ↦ X (Real.toNNReal t) ω := fun ω ↦
    (hX_cont ω).comp continuous_real_toNNReal
  have h_uncurry : StronglyMeasurable (Function.uncurry fun t ω ↦ X (Real.toNNReal t) ω) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable h_cont
      (fun t ↦ (hX_meas (Real.toNNReal t)).stronglyMeasurable)
  have h_integral : StronglyMeasurable (fun ω ↦ ∫ t, X (Real.toNNReal t) ω ∂ν) :=
    h_uncurry.integral_prod_left
  simpa only [intervalIntegral.integral_of_le habR] using h_integral.measurable

end MeasureTheory
