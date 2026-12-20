/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Yijie Wang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace
import ReasLib.Analysis.Normed.Lp.PiLp
import ReasLib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith

/-!
# Scaled Euclidean balls in coordinate space

For real `n`-tuples, the Euclidean norm is homogeneous with factor `|r|`
under scalar multiplication by `r`. It lies between the sup norm and
`√n` times the sup norm. These bounds show that each neighborhood of zero
contains a positive dilate of the closed Euclidean unit ball, and that
each bounded set is contained in such a dilate.

## References

* R. Tyrrell Rockafellar, *Convex Analysis*, Section 15.
-/

public section

open scoped Topology
open Filter

/-- The Euclidean norm scales by the absolute value of the scalar. -/
lemma piEuclideanNorm_smul {n : ℕ} (r : ℝ) (x : Fin n → ℝ) :
    Real.sqrt (dotProduct (r • x) (r • x)) = |r| * Real.sqrt (dotProduct x x) := by
  rw [EuclideanSpace.sqrt_dotProduct_self_eq_norm, EuclideanSpace.sqrt_dotProduct_self_eq_norm]
  simpa [Real.norm_eq_abs] using (norm_smul r (WithLp.toLp 2 x))

/-- Comparison of the sup norm with the Euclidean norm on `Fin n → ℝ`. -/
lemma supNorm_le_piEuclideanNorm_and_piEuclideanNorm_le_sqrt_n_mul_supNorm {n : ℕ}
    (x : Fin n → ℝ) :
    ‖x‖ ≤ Real.sqrt (dotProduct x x) ∧
      Real.sqrt (dotProduct x x) ≤ Real.sqrt (n : ℝ) * ‖x‖ := by
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1
    rw [Real.sq_sqrt (dotProduct_self_nonneg (v := x))]
    simpa only [dotProduct, pow_two] using PiLp.norm_sq_le_sum_sq n x
  · rw [EuclideanSpace.sqrt_dotProduct_self_eq_norm]
    simpa using (PiLp.norm_toLp_two_le_sqrt_card_mul x)

/-- A neighborhood of `0` contains a scaled Euclidean unit ball. -/
lemma exists_pos_smul_piEuclideanUnitBall_subset_of_zero_mem_interior {n : ℕ}
    {C : Set (Fin n → ℝ)} (hC0 : (0 : Fin n → ℝ) ∈ interior C) :
    ∃ α : ℝ, 0 < α ∧ (fun x => α • x) '' piEuclideanUnitBall n ⊆ C := by
  have hnhds : C ∈ 𝓝 (0 : Fin n → ℝ) := mem_interior_iff_mem_nhds.mp hC0
  rcases (Metric.mem_nhds_iff.mp hnhds) with ⟨r, hrpos, hball⟩
  refine ⟨r / 2, by linarith, ?_⟩
  intro x hx
  rcases hx with ⟨y, hyB, rfl⟩
  have hy_norm : ‖y‖ ≤ 1 := by
    have hle := (supNorm_le_piEuclideanNorm_and_piEuclideanNorm_le_sqrt_n_mul_supNorm (n := n) y).1
    have hyB' : Real.sqrt (dotProduct y y) ≤ (1 : ℝ) := by
      simpa [piEuclideanUnitBall] using hyB
    exact le_trans hle hyB'
  have hnorm_le : ‖(r / 2) • y‖ ≤ r / 2 := by
    calc
      ‖(r / 2) • y‖ = ‖(r / 2)‖ * ‖y‖ := by
        simpa using (norm_smul (r / 2) y)
      _ = |r / 2| * ‖y‖ := by
        rw [Real.norm_eq_abs]
      _ ≤ |r / 2| * 1 := by
        exact mul_le_mul_of_nonneg_left hy_norm (abs_nonneg _)
      _ = r / 2 := by
        have hrpos' : 0 < r / 2 := by linarith
        simp [abs_of_pos hrpos']
  have hnorm_lt : ‖(r / 2) • y‖ < r := by
    exact lt_of_le_of_lt hnorm_le (by linarith)
  have hmem : (r / 2) • y ∈ Metric.ball (0 : Fin n → ℝ) r := by
    have : dist ((r / 2) • y) (0 : Fin n → ℝ) < r := by
      simpa [dist_eq_norm] using hnorm_lt
    simpa [Metric.mem_ball] using this
  exact hball hmem

/-- A bounded set is contained in a scaled Euclidean unit ball. -/
lemma exists_pos_smul_piEuclideanUnitBall_superset_of_isBounded {n : ℕ}
    {C : Set (Fin n → ℝ)} (hC_bdd : Bornology.IsBounded C) :
    ∃ β : ℝ, 0 < β ∧ (C ⊆ (fun x => β • x) '' piEuclideanUnitBall n) := by
  rcases hC_bdd.subset_closedBall (0 : Fin n → ℝ) with ⟨R, hCsub⟩
  set β : ℝ := Real.sqrt (n : ℝ) * max R 1 + 1
  have hβpos : 0 < β := by
    have hmax : 0 ≤ max R 1 := by
      have : (0 : ℝ) ≤ 1 := by linarith
      exact le_trans this (le_max_right _ _)
    have hnonneg : 0 ≤ Real.sqrt (n : ℝ) * max R 1 :=
      mul_nonneg (Real.sqrt_nonneg _) hmax
    dsimp [β]
    linarith
  refine ⟨β, hβpos, ?_⟩
  intro x hx
  have hxball : x ∈ Metric.closedBall (0 : Fin n → ℝ) R := hCsub hx
  have hxnorm : ‖x‖ ≤ R := by
    have : dist x (0 : Fin n → ℝ) ≤ R := by
      simpa [Metric.mem_closedBall] using hxball
    simpa [dist_eq_norm] using this
  have hEuclid : Real.sqrt (dotProduct x x) ≤ Real.sqrt (n : ℝ) * ‖x‖ :=
    (supNorm_le_piEuclideanNorm_and_piEuclideanNorm_le_sqrt_n_mul_supNorm (n := n) x).2
  have hnorm_le : ‖x‖ ≤ max R 1 := le_trans hxnorm (le_max_left _ _)
  have hmul_le : Real.sqrt (n : ℝ) * ‖x‖ ≤ Real.sqrt (n : ℝ) * max R 1 := by
    exact mul_le_mul_of_nonneg_left hnorm_le (Real.sqrt_nonneg _)
  have hbound : Real.sqrt (dotProduct x x) ≤ Real.sqrt (n : ℝ) * max R 1 :=
    le_trans hEuclid hmul_le
  have hbound' : Real.sqrt (dotProduct x x) ≤ β := by
    dsimp [β]
    linarith [hbound]
  have hβne : β ≠ 0 := ne_of_gt hβpos
  have hmem : (1 / β) • x ∈ piEuclideanUnitBall n := by
    have hscale : Real.sqrt (dotProduct ((1 / β) • x) ((1 / β) • x)) =
        |1 / β| * Real.sqrt (dotProduct x x) :=
      piEuclideanNorm_smul (n := n) (r := 1 / β) x
    have hpos : 0 < (1 / β) := one_div_pos.mpr hβpos
    have habs : |1 / β| = (1 / β) := abs_of_pos hpos
    have hmul : (1 / β) * Real.sqrt (dotProduct x x) ≤ (1 / β) * β := by
      exact mul_le_mul_of_nonneg_left hbound' (le_of_lt hpos)
    have hmul' : (1 / β) * β = 1 := one_div_mul_cancel hβne
    have hle : (1 / β) * Real.sqrt (dotProduct x x) ≤ (1 : ℝ) := by
      calc
        (1 / β) * Real.sqrt (dotProduct x x) ≤ (1 / β) * β := hmul
        _ = 1 := hmul'
    have hscale' :
        Real.sqrt (dotProduct ((1 / β) • x) ((1 / β) • x)) =
          (1 / β) * Real.sqrt (dotProduct x x) := by
      calc
        Real.sqrt (dotProduct ((1 / β) • x) ((1 / β) • x)) =
            |1 / β| * Real.sqrt (dotProduct x x) := hscale
        _ = (1 / β) * Real.sqrt (dotProduct x x) := by
          rw [habs]
    have hle' : Real.sqrt (dotProduct ((1 / β) • x) ((1 / β) • x)) ≤ (1 : ℝ) := by
      calc
        Real.sqrt (dotProduct ((1 / β) • x) ((1 / β) • x)) =
            (1 / β) * Real.sqrt (dotProduct x x) := hscale'
        _ ≤ 1 := hle
    simpa [piEuclideanUnitBall] using hle'
  refine ⟨(1 / β) • x, hmem, ?_⟩
  simp [β, smul_smul, one_div, hβne]
