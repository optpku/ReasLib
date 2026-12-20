/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import ReasLib.Analysis.Convex.WeakClosed
import ReasLib.Analysis.InnerProductSpace.Demiclosed
import ReasLib.Analysis.InnerProductSpace.WeakSequentialCompactness
import ReasLib.Analysis.InnerProductSpace.WeakTopology

/-!
# The Browder–Göhde–Kirk fixed-point theorem

A nonexpansive self-map of a nonempty bounded closed convex subset of a
real Hilbert space has a fixed point in that subset. Affine regularization
toward a point of the set produces contractions whose fixed points have
residuals tending to zero in norm. Weak sequential compactness and
demiclosedness then give a fixed point of the original map.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 4.
-/

universe u

open Filter Set
open scoped NNReal Topology

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `T` maps a convex set `D` into itself and `x₀ ∈ D`, the affine regularization
`x ↦ α • x₀ + (1 - α) • T x` maps `D` into itself for `0 ≤ α ≤ 1`. -/
private theorem regularized_map_mapsTo {D : Set H} (hD_convex : Convex ℝ D) {T : H → H}
    (hTD : MapsTo T D D) {x0 : H} (hx0 : x0 ∈ D) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    MapsTo (fun x ↦ α • x0 + (1 - α) • T x) D D := by
  intro x hx
  -- Rewrite the affine combination as a line-map point of the segment `[T x, x₀]`.
  have hline : (AffineMap.lineMap (T x) x0) α ∈ D :=
    hD_convex.lineMap_mem (hTD hx) hx0 hα
  simpa only [AffineMap.lineMap_apply_module, add_comm] using hline

/-- For `0 < α ≤ 1`, the affine regularization of a nonexpansive self-map of a convex set
about a point in that set is a strict contraction on the subtype with constant `1 - α`. -/
private theorem regularized_map_contractingWith {D : Set H} (hD_convex : Convex ℝ D) {T : H → H}
    (hTD : MapsTo T D D) (hT : LipschitzOnWith 1 T D) {x0 : H} (hx0 : x0 ∈ D) {α : ℝ}
    (hα_pos : 0 < α) (hα_le : α ≤ 1) :
    ContractingWith (Real.toNNReal (1 - α))
      (Set.MapsTo.restrict (fun x ↦ α • x0 + (1 - α) • T x) D D
        (regularized_map_mapsTo hD_convex hTD hx0 ⟨le_of_lt hα_pos, hα_le⟩)) := by
  let hMap :
      MapsTo (fun x ↦ α • x0 + (1 - α) • T x) D D :=
    regularized_map_mapsTo hD_convex hTD hx0 ⟨le_of_lt hα_pos, hα_le⟩
  let K : NNReal := Real.toNNReal (1 - α)
  let F : D → D := hMap.restrict (fun x ↦ α • x0 + (1 - α) • T x) D D
  change ContractingWith K F
  refine ⟨?_, ?_⟩
  · -- The contraction constant is strictly less than `1` because `α` is positive.
    exact (Real.toNNReal_lt_one).2 (sub_lt_self (1 : ℝ) hα_pos)
  · refine LipschitzWith.of_dist_le_mul ?_
    intro x y
    have hxy : ‖T x - T y‖ ≤ ‖(x : H) - y‖ := by
      simpa [dist_eq_norm] using hT.dist_le_mul x x.2 y y.2
    -- The common `α • x₀` term cancels, leaving only the scaled nonexpansive difference.
    calc
      dist (F x) (F y) =
          ‖(1 - α) • (T x - T y)‖ := by
            rw [Subtype.dist_eq]
            change dist (α • x0 + (1 - α) • T x) (α • x0 + (1 - α) • T y) = _
            rw [dist_eq_norm, add_sub_add_left_eq_sub, smul_sub]
      _ = (1 - α) * ‖T x - T y‖ := by
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hα_le)]
      _ ≤ (1 - α) * ‖(x : H) - y‖ := by
        exact mul_le_mul_of_nonneg_left hxy (sub_nonneg.mpr hα_le)
      _ = (1 - α) * dist x y := by
        rw [Subtype.dist_eq, dist_eq_norm]
      _ = K * dist x y := by
        rw [show (K : ℝ) = 1 - α by
          simp [K, Real.toNNReal_of_nonneg (sub_nonneg.mpr hα_le)]]

/-- A fixed point of the regularized map has residual
`x - T x = α • (x₀ - T x)`. -/
private theorem regularized_fixed_point_residual_eq {T : H → H} {x x0 : H} {α : ℝ}
    (hx : x = α • x0 + (1 - α) • T x) :
    x - T x = α • (x0 - T x) := by
  -- Expand the fixed-point identity and collect the `T x` terms.
  have hx' : x - T x = (α • x0 + (1 - α) • T x) - T x := by
    simpa using congrArg (fun z ↦ z - T x) hx
  calc
    x - T x = (α • x0 + (1 - α) • T x) - T x := hx'
    _ = α • (x0 - T x) := by
      rw [sub_smul, one_smul, smul_sub]
      abel

/-- If regularized fixed points satisfy a uniform bound `‖x₀ - T xₙ‖ ≤ R` and their nonnegative
parameters `αₙ` tend to zero, then the residuals `xₙ - T xₙ` converge strongly to `0`. -/
private theorem residual_tendsto_zero_of_regularized_fixed_points {D : Set H} {T : H → H}
    {x0 : H} {α : ℕ → ℝ} {xSeq : ℕ → D} {R : ℝ}
    (hbound : ∀ n, ‖x0 - T (xSeq n)‖ ≤ R)
    (hfixed : ∀ n, (xSeq n : H) = α n • x0 + (1 - α n) • T (xSeq n))
    (hα_nonneg : ∀ n, 0 ≤ α n) (hα_tendsto : Tendsto α atTop (nhds 0)) :
    Tendsto (fun n ↦ (xSeq n : H) - T (xSeq n)) atTop (nhds 0) := by
  have hnorm_le : ∀ n, ‖(xSeq n : H) - T (xSeq n)‖ ≤ α n * R := by
    intro n
    rw [regularized_fixed_point_residual_eq (hfixed n), norm_smul,
      Real.norm_of_nonneg (hα_nonneg n)]
    exact mul_le_mul_of_nonneg_left (hbound n) (hα_nonneg n)
  have hαR : Tendsto (fun n ↦ α n * R) atTop (nhds (0 * R)) := by
    exact hα_tendsto.mul tendsto_const_nhds
  -- Squeeze the residual norms between `0` and the scalar sequence `αₙ R`.
  exact squeeze_zero_norm hnorm_le (by simpa using hαR)

end

section

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The Browder–Göhde–Kirk fixed-point theorem: a nonexpansive self-map of a nonempty,
bounded, closed, convex subset of a real Hilbert space has a fixed point in that subset. -/
public theorem Function.nonempty_inter_fixedPoints_of_nonexpansive
    {D : Set H} (hD_nonempty : D.Nonempty) (hD_bounded : Bornology.IsBounded D)
    (hD_closed : IsClosed D) (hD_convex : Convex ℝ D) {T : H → H}
    (hTD : MapsTo T D D) (hT : LipschitzOnWith 1 T D) :
    (D ∩ Function.fixedPoints T).Nonempty := by
  classical
  obtain ⟨x0, hx0⟩ := hD_nonempty
  let α : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1)
  have hα_pos : ∀ n, 0 < α n := by
    intro n
    dsimp [α]
    positivity
  have hα_nonneg : ∀ n, 0 ≤ α n := by
    intro n
    exact (hα_pos n).le
  have hα_le : ∀ n, α n ≤ 1 := by
    intro n
    dsimp [α]
    have hden : 1 ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one hden
  -- The explicit choice `αₙ = 1 / (n + 1)` tends to zero.
  have hα_tendsto : Tendsto α atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let F (n : ℕ) (x : H) : H := α n • x0 + (1 - α n) • T x
  let hMap (n : ℕ) : MapsTo (F n) D D :=
    regularized_map_mapsTo hD_convex hTD hx0 ⟨hα_nonneg n, hα_le n⟩
  have hcontract (n : ℕ) :
      ContractingWith (Real.toNNReal (1 - α n)) ((hMap n).restrict (F n) D D) :=
    regularized_map_contractingWith hD_convex hTD hT hx0 (hα_pos n) (hα_le n)
  have hdist (n : ℕ) : edist x0 (F n x0) ≠ ⊤ := edist_ne_top _ _
  -- Apply the Banach fixed-point theorem on the complete subset `D`.
  let xSeq (n : ℕ) : D :=
    ⟨ContractingWith.efixedPoint' (F n) hD_closed.isComplete (hMap n) (hcontract n)
        x0 hx0 (hdist n),
      (hcontract n).efixedPoint_mem' hD_closed.isComplete (hMap n) hx0 (hdist n)⟩
  have hxSeq_fixed :
      ∀ n, (xSeq n : H) = α n • x0 + (1 - α n) • T (xSeq n) := by
    intro n
    exact ((hcontract n).efixedPoint_isFixedPt' hD_closed.isComplete (hMap n) hx0 (hdist n)).eq.symm
  obtain ⟨R, -, hR_sub⟩ := hD_bounded.subset_closedBall_lt 0 x0
  have hTxSeq_bound : ∀ n, ‖x0 - T (xSeq n)‖ ≤ R := by
    intro n
    have hmem : T (xSeq n) ∈ D := hTD (xSeq n).2
    -- Boundedness gives a uniform radius around `x₀` for all images `T xₙ`.
    simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hR_sub hmem
  have hresidual :
      Tendsto (fun n ↦ (xSeq n : H) - T (xSeq n)) atTop (nhds 0) :=
    residual_tendsto_zero_of_regularized_fixed_points hTxSeq_bound hxSeq_fixed hα_nonneg
      hα_tendsto
  have hweakClosed : IsClosed ((toWeakSpace ℝ H) '' D) :=
    (isClosed_iff_weak_image_isClosed_of_convex hD_convex).1 hD_closed
  have hweakCompact : IsCompact ((toWeakSpace ℝ H) '' D) :=
    weaklyCompact_iff_weaklyClosed_and_bounded.2 ⟨hweakClosed, hD_bounded⟩
  have hweakSeqCompact : IsSeqCompact ((toWeakSpace ℝ H) '' D) :=
    (WeakSpace.isCompact_image_iff_isSeqCompact D).1 hweakCompact
  have hxSeq_mem : ∀ n, toWeakSpace ℝ H (xSeq n : H) ∈ ((toWeakSpace ℝ H) '' D) := by
    intro n
    exact ⟨xSeq n, (xSeq n).2, rfl⟩
  obtain ⟨xWeak, hxWeak_mem, φ, hφ, hφconv⟩ := hweakSeqCompact hxSeq_mem
  rcases hxWeak_mem with ⟨x, hxD, rfl⟩
  let ySeq : ℕ → H := fun n ↦ xSeq (φ n)
  have hySeq_mem : ∀ n, ySeq n ∈ D := by
    intro n
    exact (xSeq (φ n)).2
  have hySeq_weak :
      Tendsto (fun n ↦ toWeakSpace ℝ H (ySeq n)) atTop (nhds (toWeakSpace ℝ H x)) := by
    -- Sequential compactness provides a weakly convergent ambient subsequence.
    exact hφconv
  have hySeq_residual :
      Tendsto (fun n ↦ ySeq n - T (ySeq n)) atTop (nhds 0) := by
    -- Strong convergence of the residuals is preserved under subsequences.
    exact hresidual.comp hφ.tendsto_atTop
  have hweakSeqClosed : IsSeqClosed ((toWeakSpace ℝ H) '' D) :=
    hweakClosed.isSeqClosed
  have hlimit_residual : x - T x = 0 := by
    -- Apply Browder demiclosedness to the weakly convergent approximate fixed-point subsequence.
    exact
      _root_.browder_demiclosedness_principle hweakSeqClosed hT hySeq_mem hySeq_weak hySeq_residual
  have hfix : x ∈ Function.fixedPoints T := by
    -- A zero residual is exactly the fixed-point condition.
    exact Function.mem_fixedPoints_iff.mpr (sub_eq_zero.mp hlimit_residual).symm
  exact ⟨x, ⟨hxD, hfix⟩⟩

end
