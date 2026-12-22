/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.PathSpace.Borel
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import ReasLib.MeasureTheory.Measure.Uniqueness
import Mathlib.MeasureTheory.Constructions.Cylinders

/-!
# Finite-dimensional marginals of continuous path laws

Evaluating a continuous real path at a fixed finite tuple of times
pushes its law forward to a probability measure on a finite real
product. Agreement on all such marginals implies agreement on the Borel
σ-algebra of path space. For each tuple the marginal map is continuous
in the weak topologies, since the tuple evaluation is continuous.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 21.
-/

public section

open MeasureTheory
open scoped BrownianPathSpace

namespace BrownianPathSpace

/-- Finite restriction maps on the path space are measurable. -/
private theorem measurable_finsetRestrict (I : Finset NNReal) :
    Measurable (fun ω : BrownianPathSpace ↦ I.restrict (ω : NNReal → ℝ)) := by
  -- Each restricted coordinate is an evaluation map at a deterministic time.
  exact Measurable.of_eval fun i ↦ (continuous_eval_const (i : NNReal)).measurable

/-- For a fixed finite tuple of observation times, the marginal depends continuously on
the path law in the weak topologies. The tuple evaluation is continuous coordinatewise. -/
theorem continuous_marginal {n : ℕ} (times : Fin (n + 1) → NNReal) :
    Continuous (fun μ : ProbabilityMeasure BrownianPathSpace ↦ marginal μ times) := by
  exact ProbabilityMeasure.continuous_map
    (continuous_pi fun i ↦ continuous_eval_const (times i))

end BrownianPathSpace
