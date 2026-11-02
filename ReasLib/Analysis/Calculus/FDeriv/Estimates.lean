/-
Copyright (c) 2023 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Ziyu Wang, Zaiwen Wen
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! # Closed-ball remainder estimates for Fréchet derivatives -/
@[expose] public section
open Topology

/-- A Fréchet derivative is characterized by arbitrarily small relative remainder bounds
on some closed ball. The codomain and scalar field need not be real. -/
theorem hasFDerivAt_iff_forall_norm_sub_le
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {f' : E →L[𝕜] F} {x : E} :
    HasFDerivAt f f' x ↔ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ y : E,
      ‖x - y‖ ≤ δ → ‖f y - f x - f' (y - x)‖ ≤ ε * ‖x - y‖ := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hbound⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h hε)
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    simpa only [norm_sub_rev x y] using! hbound (by simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using! hy)
  · intro h ε hε
    obtain ⟨δ, hδ, hbound⟩ := h ε hε
    apply Metric.nhds_basis_closedBall.mem_iff.mpr
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    simpa only [norm_sub_rev x y] using! hbound y (by simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using! hy)
