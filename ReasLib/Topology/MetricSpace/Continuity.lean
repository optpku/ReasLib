/-
Copyright (c) 2023 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! # Continuity expressed by closed-ball estimates -/
public section
open Topology

/-- Continuity at a point in terms of non-strict estimates on closed balls. -/
theorem Metric.continuousAt_iff_forall_closedBall
    {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] {f : E → F} {x : E} :
    ContinuousAt f x ↔ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ y : E, dist y x ≤ δ → dist (f y) (f x) ≤ ε := by
  simpa only [ContinuousAt, Set.MapsTo, Metric.mem_closedBall] using
    (Metric.nhds_basis_closedBall.tendsto_iff Metric.nhds_basis_closedBall :
      Filter.Tendsto f (𝓝 x) (𝓝 (f x)) ↔ _)
