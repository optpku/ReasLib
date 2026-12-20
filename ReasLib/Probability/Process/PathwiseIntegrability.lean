/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Process.Adapted
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Locally square-integrable processes

A real-valued process on nonnegative time is locally square-integrable if it is
progressively measurable and, for each finite horizon, its squared sample paths
are almost surely Lebesgue-integrable up to that horizon. This module defines the
subtype of such processes and gives lemmas for using the two conditions separately.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 25.
-/

public section

namespace MeasureTheory

universe u

variable {Ω : Type u} [m : MeasurableSpace Ω]

/-- A real-valued process is locally square-integrable if it is progressively measurable and,
for each finite horizon, its squared sample paths are Lebesgue-integrable on the interval
from zero to that horizon almost surely. -/
@[expose] def IsLocallySquareIntegrableProcess (ℱ : Filtration NNReal m) (μ : Measure Ω)
    (H : NNReal → Ω → ℝ) : Prop :=
  IsStronglyProgressive ℱ H ∧
    ∀ T : NNReal, ∀ᵐ ω ∂μ,
      IntegrableOn (fun s : ℝ ↦ (H s.toNNReal ω) ^ 2) (Set.Icc (0 : ℝ) (T : ℝ)) volume

/-- The space `𝓔_loc` of locally square-integrable real-valued processes for the filtration
`ℱ` and sample measure `μ`. -/
abbrev LocallySquareIntegrableProcess (ℱ : Filtration NNReal m) (μ : Measure Ω) :=
  {H : NNReal → Ω → ℝ // IsLocallySquareIntegrableProcess ℱ μ H}

namespace IsLocallySquareIntegrableProcess

variable {ℱ : Filtration NNReal m} {μ : Measure Ω} {H : NNReal → Ω → ℝ}

/-- A locally square-integrable process is progressively measurable. -/
theorem progMeasurable (hH : IsLocallySquareIntegrableProcess ℱ μ H) :
    IsStronglyProgressive ℱ H :=
  hH.1

/-- For each finite horizon, a locally square-integrable process has almost surely square-
integrable sample paths on the interval from zero to that horizon. -/
theorem intervalIntegrable
    (hH : IsLocallySquareIntegrableProcess ℱ μ H) (T : NNReal) :
    ∀ᵐ ω ∂μ,
      IntegrableOn (fun s : ℝ ↦ (H s.toNNReal ω) ^ 2) (Set.Icc (0 : ℝ) (T : ℝ)) volume :=
  hH.2 T

end IsLocallySquareIntegrableProcess

/-- Local square-integrability amounts to progressive measurability and almost-sure
square-integrability of the sample paths on each finite interval starting at zero. -/
theorem isLocallySquareIntegrableProcess_iff
    (ℱ : Filtration NNReal m) (μ : Measure Ω) (H : NNReal → Ω → ℝ) :
    IsLocallySquareIntegrableProcess ℱ μ H ↔
      IsStronglyProgressive ℱ H ∧
        ∀ T : NNReal, ∀ᵐ ω ∂μ,
          IntegrableOn (fun s : ℝ ↦ (H s.toNNReal ω) ^ 2) (Set.Icc (0 : ℝ) (T : ℝ)) volume :=
  Iff.rfl

end MeasureTheory
