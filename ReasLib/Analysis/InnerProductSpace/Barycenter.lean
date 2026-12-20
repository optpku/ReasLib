/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.FirmlyNonexpansive
public import ReasLib.Analysis.InnerProductSpace.WeightedSums
public import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Weighted barycenter defects in real inner product spaces -/

open scoped BigOperators InnerProductSpace
open SubtypeFirmness

universe u v

variable {ι : Type u} {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace InnerProductSpace

/-- For coefficients summing to one, the weighted sum of vectors centered at `c` equals
the weighted sum of the original vectors minus `c`. -/
private lemma sum_smul_sub_of_sum_eq_one
    (s : Finset ι) (α : ι → ℝ) (f : ι → H) (c : H)
    (hα : ∑ i ∈ s, α i = 1) :
    ∑ i ∈ s, α i • (f i - c) = (∑ i ∈ s, α i • f i) - c := by
  calc
    ∑ i ∈ s, α i • (f i - c) = ∑ i ∈ s, (α i • f i - α i • c) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [smul_sub]
    _ = (∑ i ∈ s, α i • f i) - ∑ i ∈ s, α i • c := by
      rw [Finset.sum_sub_distrib]
    _ = (∑ i ∈ s, α i • f i) - (∑ i ∈ s, α i) • c := by
      rw [← Finset.sum_smul]
    _ = (∑ i ∈ s, α i • f i) - c := by
      rw [hα, one_smul]

/-- Zarantonello's weighted identity for a self-map at a barycenter with real weights summing
to one. The squared image barycenter defect plus the weighted pairing of centered image and
residual differences equals half the weighted double sum of pairwise image and residual
difference inner products. -/
public theorem barycenter_defect_sq_add_residual_inner_eq
    (s : Finset ι) (T : H → H) (x : ι → H) (α : ι → ℝ) (y : H)
    (hy : y = ∑ i ∈ s, α i • x i) (hα_sum : ∑ i ∈ s, α i = 1) :
    ‖T y - ∑ i ∈ s, α i • T (x i)‖ ^ (2 : ℕ) +
      ∑ i ∈ s, α i * ⟪T y - T (x i), (y - T y) - (x i - T (x i))⟫_ℝ =
      (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s,
        α i * α j * ⟪T (x i) - T (x j), (x i - T (x i)) - (x j - T (x j))⟫_ℝ := by
  let u : ι → H := fun i ↦ T (x i) - T y
  let v : ι → H := fun i ↦ (x i - T (x i)) - (y - T y)
  have hcore :
      ⟪∑ i ∈ s, α i • u i, ∑ j ∈ s, α j • v j⟫_ℝ +
          (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, α i * α j * ⟪u i - u j, v i - v j⟫_ℝ =
        ∑ i ∈ s, α i * ⟪u i, v i⟫_ℝ :=
    inner_weighted_sum_add_half_pairwise_eq_sum_inner s u v α hα_sum
  have hu_sum :
      ∑ i ∈ s, α i • u i = (∑ i ∈ s, α i • T (x i)) - T y := by
    -- Rewrite the centered image family using the weight sum `1`.
    simpa [u] using sum_smul_sub_of_sum_eq_one s α (fun i ↦ T (x i)) (T y) hα_sum
  have hv_sum :
      ∑ i ∈ s, α i • v i = T y - ∑ i ∈ s, α i • T (x i) := by
    -- Rewrite the centered residual family and then use the barycenter identity for `y`.
    calc
      ∑ i ∈ s, α i • v i
          = (∑ i ∈ s, α i • (x i - T (x i))) - (y - T y) := by
              simpa [v] using
                sum_smul_sub_of_sum_eq_one s α
                  (fun i ↦ x i - T (x i)) (y - T y) hα_sum
      _ = ((∑ i ∈ s, α i • x i) - ∑ i ∈ s, α i • T (x i)) - (y - T y) := by
            have hsplit :
                ∑ i ∈ s, α i • (x i - T (x i)) =
                  (∑ i ∈ s, α i • x i) - ∑ i ∈ s, α i • T (x i) := by
              calc
                ∑ i ∈ s, α i • (x i - T (x i))
                    = ∑ i ∈ s, (α i • x i - α i • T (x i)) := by
                        refine Finset.sum_congr rfl ?_
                        intro i hi
                        rw [smul_sub]
                _ = (∑ i ∈ s, α i • x i) - ∑ i ∈ s, α i • T (x i) := by
                      rw [Finset.sum_sub_distrib]
            rw [hsplit]
      _ = T y - ∑ i ∈ s, α i • T (x i) := by
            rw [hy]
            abel_nf
  have hpairwise :
      ∑ i ∈ s, ∑ j ∈ s, α i * α j * ⟪u i - u j, v i - v j⟫_ℝ =
        ∑ i ∈ s, ∑ j ∈ s,
          α i * α j * ⟪T (x i) - T (x j), (x i - T (x i)) - (x j - T (x j))⟫_ℝ := by
    -- The pairwise differences lose the centered basepoint `y`.
    refine Finset.sum_congr rfl ?_
    intro i hi
    refine Finset.sum_congr rfl ?_
    intro j hj
    have huij : u i - u j = T (x i) - T (x j) := by
      dsimp [u]
      abel_nf
    have hvij : v i - v j = (x i - T (x i)) - (x j - T (x j)) := by
      dsimp [v]
      abel_nf
    rw [huij, hvij]
  have hdiag :
      ∑ i ∈ s, α i * ⟪u i, v i⟫_ℝ =
        ∑ i ∈ s, α i * ⟪T y - T (x i), (y - T y) - (x i - T (x i))⟫_ℝ := by
    -- Each diagonal term is unchanged because both arguments are simultaneously negated.
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hinner :
        ⟪u i, v i⟫_ℝ = ⟪T y - T (x i), (y - T y) - (x i - T (x i))⟫_ℝ := by
      dsimp [u, v]
      have hterm : T (x i) - T y = -(T y - T (x i)) := by
        abel_nf
      have hres : (x i - T (x i)) - (y - T y) = -((y - T y) - (x i - T (x i))) := by
        abel_nf
      simp only [hterm, hres, inner_neg_left, inner_neg_right, neg_neg]
    rw [hinner]
  rw [hu_sum, hv_sum, hpairwise, hdiag] at hcore
  have hinner :
      ⟪(∑ i ∈ s, α i • T (x i)) - T y, T y - ∑ i ∈ s, α i • T (x i)⟫_ℝ =
        -‖T y - ∑ i ∈ s, α i • T (x i)‖ ^ (2 : ℕ) := by
    have hneg :
        (∑ i ∈ s, α i • T (x i)) - T y =
          -(T y - ∑ i ∈ s, α i • T (x i)) := by
      abel_nf
    -- The two centered barycenters are negatives of one another.
    rw [hneg, inner_neg_left, real_inner_self_eq_norm_sq]
  rw [hinner] at hcore
  -- Move the negative squared norm to the other side to obtain the displayed identity.
  linarith

/-- For a self-map at a barycenter with real weights summing to one, the squared image
barycenter defect plus the weighted input-minus-image squared-distance gap from the centers
equals half the weighted double sum of pairwise input-minus-image squared-distance gaps. -/
public theorem barycenter_defect_sq_add_norm_gap_eq
    (s : Finset ι) (T : H → H) (x : ι → H) (α : ι → ℝ) (y : H)
    (hy : y = ∑ i ∈ s, α i • x i) (hα_sum : ∑ i ∈ s, α i = 1) :
    ‖T y - ∑ i ∈ s, α i • T (x i)‖ ^ (2 : ℕ) +
      ∑ i ∈ s, α i * (‖y - x i‖ ^ (2 : ℕ) - ‖T y - T (x i)‖ ^ (2 : ℕ)) =
      (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s,
        α i * α j * (‖x i - x j‖ ^ (2 : ℕ) - ‖T (x i) - T (x j)‖ ^ (2 : ℕ)) := by
  have hinput_sum : (∑ i ∈ s, α i • (x i - y)) = 0 := by
    rw [sum_smul_sub_of_sum_eq_one s α x y hα_sum, ← hy, sub_self]
  have himage_sum : (∑ i ∈ s, α i • (T (x i) - T y)) =
      (∑ i ∈ s, α i • T (x i)) - T y :=
    sum_smul_sub_of_sum_eq_one s α (fun i ↦ T (x i)) (T y) hα_sum
  have hinput := norm_weighted_sum_sq_add_half_pairwise_eq_sum_norm_sq
    s (fun i ↦ x i - y) α hα_sum
  have himage := norm_weighted_sum_sq_add_half_pairwise_eq_sum_norm_sq
    s (fun i ↦ T (x i) - T y) α hα_sum
  -- The centers cancel in pairwise differences and reverse in the diagonal norms.
  have hinput_norm (i : ι) : ‖x i - y‖ = ‖y - x i‖ := norm_sub_rev _ _
  have himage_norm (i : ι) : ‖T (x i) - T y‖ = ‖T y - T (x i)‖ := norm_sub_rev _ _
  have hdefect_norm : ‖(∑ i ∈ s, α i • T (x i)) - T y‖ =
      ‖T y - ∑ i ∈ s, α i • T (x i)‖ := norm_sub_rev _ _
  simp only [hinput_sum, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add,
    sub_sub_sub_cancel_right, hinput_norm] at hinput
  simp only [himage_sum, hdefect_norm, sub_sub_sub_cancel_right, himage_norm] at himage
  simp only [mul_sub, Finset.sum_sub_distrib]
  linarith only [hinput, himage]

end InnerProductSpace

/-- For a map whose restriction to a convex set is firmly nonexpansive, the squared image
barycenter defect is bounded by half the weighted double sum of pairwise image and residual
difference inner products. The family lies in the convex set and its weights are nonnegative
and sum to one. -/
public theorem SubtypeFirmness.FirmlyNonexpansiveOn.barycenter_defect_sq_le
    (s : Finset ι) (D : Set H) (hD : Convex ℝ D) (T : H → H) (x : ι → H) (α : ι → ℝ) (y : H)
    (hy : y = ∑ i ∈ s, α i • x i) (hα_nonneg : ∀ i ∈ s, 0 ≤ α i)
    (hα_sum : ∑ i ∈ s, α i = 1) (hx : ∀ i ∈ s, x i ∈ D)
    (hT : FirmlyNonexpansiveOn D (fun z : D ↦ T z)) :
    ‖T y - ∑ i ∈ s, α i • T (x i)‖ ^ (2 : ℕ) ≤
      (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s,
        α i * α j * ⟪T (x i) - T (x j), (x i - T (x i)) - (x j - T (x j))⟫_ℝ := by
  have hy_mem : y ∈ D := by
    -- Nonnegative coefficients summing to `1` keep the barycenter inside the convex set.
    rw [hy]
    exact hD.sum_mem hα_nonneg hα_sum hx
  have hresidual :
      ∀ a b : D, 0 ≤ ⟪T a - T b,
        residualMap D (fun z : D ↦ T z) a - residualMap D (fun z : D ↦ T z) b⟫_ℝ :=
    ((SubtypeFirmness.firmlyNonexpansiveOn_tfae D (fun z : D ↦ T z)).out 1 5).mp hT
  have hcorrection_nonneg :
      0 ≤ ∑ i ∈ s, α i * ⟪T y - T (x i), (y - T y) - (x i - T (x i))⟫_ℝ := by
    -- Each correction term is nonnegative by firm nonexpansiveness, and each weight is nonnegative.
    refine Finset.sum_nonneg ?_
    intro i hi
    exact mul_nonneg (hα_nonneg i hi)
      (by simpa only [residualMap] using hresidual ⟨y, hy_mem⟩ ⟨x i, hx i hi⟩)
  have hidentity :=
    InnerProductSpace.barycenter_defect_sq_add_residual_inner_eq s T x α y hy hα_sum
  -- Drop the nonnegative correction sum from the exact identity.
  linarith

/-- For a nonexpansive map on a convex set, the squared image barycenter defect is bounded
by half the weighted double sum of pairwise input-minus-image squared-distance gaps. The
family lies in the convex set and its weights are nonnegative and sum to one. -/
public theorem zarantonello_weighted_nonexpansive_inequality
    (s : Finset ι) (D : Set H) (hD : Convex ℝ D) (T : H → H) (x : ι → H) (α : ι → ℝ) (y : H)
    (hy : y = ∑ i ∈ s, α i • x i) (hα_nonneg : ∀ i ∈ s, 0 ≤ α i)
    (hα_sum : ∑ i ∈ s, α i = 1) (hx : ∀ i ∈ s, x i ∈ D) (hT : LipschitzOnWith 1 T D) :
    ‖T y - ∑ i ∈ s, α i • T (x i)‖ ^ (2 : ℕ) ≤
      (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s,
        α i * α j * (‖x i - x j‖ ^ (2 : ℕ) - ‖T (x i) - T (x j)‖ ^ (2 : ℕ)) := by
  have hy_mem : y ∈ D := by
    -- Nonnegative coefficients summing to `1` keep the barycenter inside the convex set.
    rw [hy]
    exact hD.sum_mem hα_nonneg hα_sum hx
  have hcorrection_nonneg :
      0 ≤ ∑ i ∈ s, α i * (‖y - x i‖ ^ (2 : ℕ) - ‖T y - T (x i)‖ ^ (2 : ℕ)) := by
    -- Each gap is nonnegative because `T` is `1`-Lipschitz on `D`.
    refine Finset.sum_nonneg ?_
    intro i hi
    have hdist' : dist (T y) (T (x i)) ≤ dist y (x i) := by
      simpa only [NNReal.coe_one, one_mul] using hT.dist_le_mul y hy_mem (x i) (hx i hi)
    have hdist : ‖T y - T (x i)‖ ≤ ‖y - x i‖ := by
      simpa [dist_eq_norm] using hdist'
    have hsq :
        ‖T y - T (x i)‖ ^ (2 : ℕ) ≤ ‖y - x i‖ ^ (2 : ℕ) :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hdist
    have hgap : 0 ≤ ‖y - x i‖ ^ (2 : ℕ) - ‖T y - T (x i)‖ ^ (2 : ℕ) := by
      linarith
    exact mul_nonneg (hα_nonneg i hi) hgap
  have hidentity :=
    InnerProductSpace.barycenter_defect_sq_add_norm_gap_eq s T x α y hy hα_sum
  -- Drop the nonnegative correction sum from the exact norm-gap identity.
  linarith
