/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.PuncturedConnected
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.LocallyConvex.WithSeminorms

set_option autoImplicit false

open Filter Set
open scoped Topology

theorem ChartedSpace.isPathConnected_compl_singleton
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [PreconnectedSpace M]
    (hdim : 1 < Module.rank ℝ E) (p : M) :
    IsPathConnected ({p}ᶜ : Set M) := by
  let _ : T1Space M := ChartedSpace.t1Space E M
  let _ : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace E M
  simpa [Set.sdiff_eq] using isOpen_univ.isPathConnected_sdiff_singleton_of_chart
    isPreconnected_univ (mem_univ p) hdim (chartAt E p) (mem_chart_source E p)

theorem ModelWithCorners.isPathConnected_compl_singleton
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [PreconnectedSpace M]
    (hdim : 1 < Module.rank ℝ E) (p : M) :
    IsPathConnected ({p}ᶜ : Set M) := by
  let _ : ChartedSpace E H := I.toHomeomorph.symm.chartedSpace
  let _ : ChartedSpace E M := ChartedSpace.comp E H M
  exact ChartedSpace.isPathConnected_compl_singleton hdim p
