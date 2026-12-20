/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Topology.PiecewiseLinear.PLBallSphere
import ReasLib.AlgebraicTopology.FundamentalGroup.Covering
import Mathlib.Topology.Algebra.Module.LocallyConvex

noncomputable section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IsPLBall.simplyConnectedSpace [FiniteDimensional ℝ E] {n : ℕ} {D : Set E}
    (hD : IsPLBall n D) : SimplyConnectedSpace D := by
  obtain ⟨f, hf⟩ := hD
  let _ : ContractibleSpace (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))) :=
    (Convexity.StdSimplex.convex_coordinateSet ℝ (Fin (n + 1))).contractibleSpace
      ⟨_, Convexity.StdSimplex.single_mem_coordinateSet ℝ (0 : Fin (n + 1))⟩
  exact hf.homeomorph.symm.toHomotopyEquiv.simplyConnectedSpace

theorem IsPLBall.locallyPathConnectedSpace [FiniteDimensional ℝ E] {n : ℕ} {D : Set E}
    (hD : IsPLBall n D) : LocallyPathConnectedSpace D := by
  obtain ⟨f, hf⟩ := hD
  let _ : LocallyPathConnectedSpace (Convexity.StdSimplex.coordinateSet ℝ (Fin (n + 1))) :=
    (Convexity.StdSimplex.convex_coordinateSet ℝ (Fin (n + 1))).locallyPathConnectedSpace
  exact hf.homeomorph.symm.isOpenEmbedding.locallyPathConnectedSpace

end DifferentialGeometry.Topology.PiecewiseLinear

namespace IsCoveringMap

open DifferentialGeometry.Topology.PiecewiseLinear

universe u v w

variable {X' : Type u} {X : Type v} [TopologicalSpace X'] [TopologicalSpace X]
  {p : X' → X}

theorem exists_unique_lift_of_isPLBall (hp : IsCoveringMap p)
    {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} {D : Set E} (hD : IsPLBall n D) (f : C(D, X)) (x₀ : D) (e₀ : X')
    (h₀ : p e₀ = f x₀) : ∃! g : C(D, X'), p ∘ g = f ∧ g x₀ = e₀ := by
  let _ : SimplyConnectedSpace D := hD.simplyConnectedSpace
  let _ : LocallyPathConnectedSpace D := hD.locallyPathConnectedSpace
  obtain ⟨g, hg, huniq⟩ := hp.existsUnique_continuousMap_lifts f x₀ e₀ h₀
  exact ⟨g, ⟨hg.2, hg.1⟩, fun g' hg' ↦ huniq g' ⟨hg'.2, hg'.1⟩⟩

end IsCoveringMap
