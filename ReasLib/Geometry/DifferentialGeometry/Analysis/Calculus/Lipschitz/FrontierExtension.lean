/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Analysis.Convex.Lipschitz.Piecewise
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.Positivity

section

noncomputable section

open Set
open scoped NNReal

namespace DifferentialGeometry.Analysis

open Classical in
@[deprecated_arg hU _hU (since := "2026-12-15")]
theorem _root_.LipschitzOnWith.piecewise_const_of_eq_on_frontier
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PseudoMetricSpace F]
    {U K : Set E} {f : E → F} {c : F} {L : ℝ≥0}
    (hf : LipschitzOnWith L f (closure U ∩ K)) (_hU : IsOpen U) (hK : Convex ℝ K)
    (hfront : ∀ q ∈ frontier U ∩ K, f q = c) :
    LipschitzOnWith L (U.piecewise f (fun _ => c)) K := by
  have hm : LipschitzOnWith 0 (fun _ : E => c) (K ∩ closure Uᶜ) :=
    fun _ _ => by simp
  rw [Set.inter_comm] at hf
  simpa using LipschitzOnWith.piecewise_of_eqOn_frontier hK hf hm
    (fun _ h => hfront _ ⟨h.2, h.1⟩)

open Classical in
theorem _root_.LipschitzOnWith.piecewise_sub_const_of_eq_on_frontier
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    {U K : Set E} {f : E → F} {c : F} {L : ℝ≥0}
    (hf : LipschitzOnWith L f (closure U ∩ K)) (hU : IsOpen U) (hK : Convex ℝ K)
    (hfront : ∀ q ∈ frontier U ∩ K, f q = c) :
    LipschitzOnWith L (U.piecewise (fun x => f x - c) (fun _ => 0)) K := by
  classical
  have hsub : LipschitzOnWith L (fun x => f x - c) (closure U ∩ K) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [dist_sub_right] using hf.dist_le_mul x hx y hy
  exact hsub.piecewise_const_of_eq_on_frontier hU hK (fun q hq => by rw [hfront q hq, sub_self])

open Classical in
theorem _root_.LipschitzOnWith.piecewise_sub_const_on_ball_of_eq_on_frontier
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    {U : Set E} {f : E → F} {c : F} {L : ℝ≥0} {p : E} {R : ℝ}
    (hf : LipschitzOnWith L f (closure U ∩ Metric.ball p R)) (hU : IsOpen U)
    (hfront : ∀ q ∈ frontier U ∩ Metric.ball p R, f q = c) :
    LipschitzOnWith L (U.piecewise (fun x => f x - c) (fun _ => 0)) (Metric.ball p R) :=
  hf.piecewise_sub_const_of_eq_on_frontier hU (convex_ball p R) hfront

end DifferentialGeometry.Analysis

end

end
