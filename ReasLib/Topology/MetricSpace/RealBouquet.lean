/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Analysis.Normed.Lp.Finsupp
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Sets.OpenCover
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bouquets of real lines

`Metric.RealBouquet ι` is the union of the coordinate axes in the `L¹` direct sum
`WithLp 1 (ι →₀ ℝ)`.  Thus all axes have one common origin, while the metric restricts to the
ordinary metric on every axis.  Metric balls at the origin give the uniform neighbourhoods across
all branches.
-/

@[expose] public section

open Filter TopologicalSpace
open scoped NNReal

noncomputable section

universe u

namespace Metric

/-- The closed exponent fact used by the canonical `L¹` metric. -/
instance instFactOneLeOneNNReal : Fact ((1 : ℝ≥0) ≤ 1) :=
  ⟨le_rfl⟩

/-- The bouquet of real lines indexed by `ι`, realized as the vectors supported on at most one
coordinate in the `L¹` direct sum. -/
@[stacks 01BL "bouquet of real lines"]
def RealBouquet (ι : Type u) :=
  {x : WithLp (1 : ℝ≥0) (ι →₀ ℝ) //
    Finset.card ((WithLp.ofLp x : ι →₀ ℝ).support) ≤ 1}

namespace RealBouquet

variable {ι : Type u}

/-- The metric inherited from the ambient `L¹` direct sum. -/
noncomputable instance instMetricSpace : MetricSpace (RealBouquet ι) :=
  Subtype.metricSpace

/-- The `i`th coordinate of a point in a real bouquet. -/
def coordinate (i : ι) (x : RealBouquet ι) : ℝ :=
  x.1.ofLp i

/-- The signed coordinate on the unique branch containing a point, with value zero at the common
origin. -/
def axisValue (x : RealBouquet ι) : ℝ :=
  x.1.ofLp.sum fun _ r ↦ r

/-- The punctured part of one branch, described by its nonzero coordinate. -/
def branchAway (i : ι) : Set (RealBouquet ι) :=
  {x | coordinate i x ≠ 0}

end RealBouquet

end Metric
