module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Basic.Real.Pointwise

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

/-!
A finite family of real continuous linear functionals assembles into a signed stack through
`ContinuousLinearMap.pi` and the inverse of `PiLp.continuousLinearEquiv`. Its finite ℓ¹ norm is
computed by adding the absolute values of the positive and negative coordinates. The operator
norm is the supremum of these pointwise norms over the unit sphere.
-/

@[expose] public section

noncomputable section

open Metric
open scoped BigOperators Pointwise

universe u

namespace ContinuousLinearMap

variable {ι : Type*} [Fintype ι]
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The canonical signed stack `Â[a]` attached to the row family `a`, with coordinates `aᵢ` and
`-aᵢ` on the signed index set `ι ⊕ ι`. -/
abbrev signedRowStack (a : ι → StrongDual ℝ E) : E →L[ℝ] PiLp 1 (fun _ : ι ⊕ ι ↦ ℝ) :=
  (PiLp.continuousLinearEquiv 1 ℝ (fun _ : ι ⊕ ι ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (Sum.elim a (-a)))

-- Proof sketch: expand the `ℓ¹` norm in `PiLp 1`; the signed stack has coordinates
-- `a_i x` and `-a_i x` over `ι ⊕ ι`, so the absolute values add to
-- `2 * ∑ j, |a j x|`.
/-- For the canonical signed stack attached to the row family `a`, the `ℓ¹` norm of the image of
`x` is twice the sum of the absolute row evaluations. -/
theorem signedRowStack_norm_apply
    (a : ι → StrongDual ℝ E) (x : E) :
    ‖signedRowStack a x‖ = 2 * ∑ j, |a j x| := by
  -- Expand the `PiLp 1` norm and split the signed coordinates into the two copies of `ι`.
  rw [PiLp.norm_eq_of_L1]
  change (∑ j : ι ⊕ ι, ‖WithLp.toLp 1 (ContinuousLinearMap.pi (Sum.elim a (-a)) x) j‖) =
    2 * ∑ j, |a j x|
  simp [ContinuousLinearMap.pi_apply, Fintype.sum_sum_type, two_mul, Real.norm_eq_abs]

-- Proof sketch: combine `signedRowStack_norm_apply` with
-- `ContinuousLinearMap.sSup_sphere_eq_norm` for the canonical stacked map.
/-- The operator norm of the canonical signed stack equals twice the supremum
over the unit sphere of the sum of the absolute row evaluations. -/
theorem signedRowStack_opNorm_eq
    (a : ι → StrongDual ℝ E) :
    ‖signedRowStack a‖ =
      2 * sSup ((fun x : E ↦ ∑ j, |a j x|) '' sphere (0 : E) 1) := by
  let S : Set ℝ := (fun x : E ↦ ∑ j, |a j x|) '' sphere (0 : E) 1
  -- Rewrite the operator norm as the supremum of the pointwise stacked norms on the unit sphere.
  calc
    ‖signedRowStack a‖ = sSup ((fun x : E ↦ ‖signedRowStack a x‖) '' sphere (0 : E) 1) := by
      simpa using (ContinuousLinearMap.sSup_sphere_eq_norm (signedRowStack a)).symm
    _ = sSup ((2 : ℝ) • S) := by
      -- Each pointwise stacked norm is exactly `2` times the absolute-row sum at the same `x`.
      congr 1
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨∑ j, |a j x|, ⟨x, hx, rfl⟩, ?_⟩
        simpa [smul_eq_mul] using (signedRowStack_norm_apply a x).symm
      · rintro ⟨z, hz, rfl⟩
        rcases hz with ⟨x, hx, rfl⟩
        exact ⟨x, hx, by simpa [smul_eq_mul] using signedRowStack_norm_apply a x⟩
    _ = 2 * sSup S := by
      simpa [smul_eq_mul] using
        (Real.sSup_smul_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)) S)

/-- The absolute evaluation of any row is bounded by the full sum of absolute row evaluations. -/
private lemma single_row_abs_le_abs_rowSum
    (a : ι → StrongDual ℝ E) (j : ι) (x : E) :
    |a j x| ≤ ∑ i, |a i x| := by
  -- Compare the `j`-th term with the full nonnegative finite sum.
  simpa using
    (Finset.single_le_sum
      (f := fun i : ι ↦ |a i x|)
      (fun i _ ↦ abs_nonneg (a i x))
      (Finset.mem_univ j))

/-- On the unit sphere, the sum of absolute row evaluations is bounded by the sum of the row
operator norms. -/
private lemma abs_rowSum_le_sum_rowNorm_on_sphere
    (a : ι → StrongDual ℝ E) {x : E} (hx : x ∈ sphere (0 : E) 1) :
    ∑ j, |a j x| ≤ ∑ j, ‖a j‖ := by
  have hxnorm : ‖x‖ = 1 := by
    simpa [Metric.mem_sphere, dist_eq_norm] using hx
  -- Bound each row evaluation by the row norm and sum the coordinatewise estimates.
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc
    |a j x| = ‖a j x‖ := by rw [Real.norm_eq_abs]
    _ ≤ ‖a j‖ * ‖x‖ := (a j).le_opNorm x
    _ = ‖a j‖ := by simp [hxnorm]

/-- For a nonempty finite family of rows, the signed stack has operator norm at least twice the
largest row norm and at most twice the sum of the row norms. -/
theorem signedRowStack_opNorm_bounds
    (a : ι → StrongDual ℝ E) [Nonempty ι] :
    2 * Finset.univ.sup' Finset.univ_nonempty (fun j : ι ↦ ‖a j‖) ≤ ‖signedRowStack a‖ ∧
      ‖signedRowStack a‖ ≤ 2 * ∑ j, ‖a j‖ := by
  have hrow_bound : ∀ j : ι, 2 * ‖a j‖ ≤ ‖signedRowStack a‖ := by
    intro j
    have hscaled : ‖(2 : ℝ) • a j‖ ≤ ‖signedRowStack a‖ := by
      refine ContinuousLinearMap.opNorm_le_bound ((2 : ℝ) • a j) (by positivity) ?_
      intro x
      calc
        ‖((2 : ℝ) • a j) x‖ = 2 * |a j x| := by
          simp [Real.norm_eq_abs]
        _ ≤ ‖signedRowStack a x‖ := by
          calc
            2 * |a j x| ≤ 2 * ∑ i, |a i x| := by
              exact mul_le_mul_of_nonneg_left (single_row_abs_le_abs_rowSum a j x) (by norm_num)
            _ = ‖signedRowStack a x‖ := (signedRowStack_norm_apply a x).symm
        _ ≤ ‖signedRowStack a‖ * ‖x‖ := (signedRowStack a).le_opNorm x
    simpa [norm_smul, Real.norm_eq_abs] using hscaled
  constructor
  · obtain ⟨j, -, hsup⟩ :=
      Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty (fun j : ι ↦ ‖a j‖)
    calc
      2 * Finset.univ.sup' Finset.univ_nonempty (fun j : ι ↦ ‖a j‖) = 2 * ‖a j‖ := by
        rw [hsup]
      _ ≤ ‖signedRowStack a‖ := hrow_bound j
  · -- Bound the stacked map pointwise by the row-norm sum and apply the operator-norm criterion.
    have hsum : 0 ≤ ∑ j, ‖a j‖ := Finset.sum_nonneg fun j _ ↦ norm_nonneg (a j)
    calc
      ‖signedRowStack a‖ ≤ 2 * ∑ j, ‖a j‖ := by
        refine ContinuousLinearMap.opNorm_le_bound (signedRowStack a)
          (mul_nonneg (by norm_num) hsum) ?_
        intro x
        calc
          ‖signedRowStack a x‖ = 2 * ∑ j, |a j x| := signedRowStack_norm_apply a x
          _ ≤ 2 * (∑ j, ‖a j‖ * ‖x‖) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            refine Finset.sum_le_sum fun j _ ↦ ?_
            simpa only [Real.norm_eq_abs] using (a j).le_opNorm x
          _ = (2 * ∑ j, ‖a j‖) * ‖x‖ := by rw [← Finset.sum_mul, mul_assoc]

end ContinuousLinearMap

end
