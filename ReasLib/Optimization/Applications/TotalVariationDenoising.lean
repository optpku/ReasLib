/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Applications.Denoising
public import ReasLib.Algebra.BigOperators.FiniteSum
public import ReasLib.Analysis.Matrix.TotalVariation.Diagonal

/-!
# Isotropic total-variation denoising on a grid

The objective adds weighted isotropic total variation to half the squared
Frobenius distance from the data. On a nonempty rectangular grid the
variation pairs horizontal and vertical differences in the interior and
uses absolute differences on the last row and column. A second formula
splits the variation into three diagonal components for the dual block
model.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 12.
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.Frobenius

noncomputable section

variable {rows cols : ℕ}

/- The isotropic total-variation denoising objective on a nonempty matrix expands
to the quadratic data-fidelity term together with the interior and boundary
finite-difference contributions of isotropic total variation. -/
theorem isotropic_two_dimensional_total_variation_denoising_objective_formula
    (d x : Matrix (Fin (rows + 1)) (Fin (cols + 1)) ℝ) (lam : PosReal) :
    two_dimensional_total_variation_denoising_objective
        isotropic_two_dimensional_total_variation d lam x =
      ((‖x - d‖ ^ (2 : ℕ) / 2 : ℝ) : EReal) +
        ↑((lam : ℝ) *
          ((∑ i : Fin rows, ∑ j : Fin cols,
              Real.sqrt
                ((x (Fin.castSucc i) (Fin.castSucc j) - x (Fin.castSucc i) j.succ) ^ (2 : ℕ) +
                  (x (Fin.castSucc i) (Fin.castSucc j) - x i.succ (Fin.castSucc j)) ^
                    (2 : ℕ))) +
            ∑ j : Fin cols, |x (Fin.last rows) (Fin.castSucc j) - x (Fin.last rows) j.succ| +
            ∑ i : Fin rows, |x (Fin.castSucc i) (Fin.last cols) - x i.succ (Fin.last cols)|)) := by
  rw [two_dimensional_total_variation_denoising_objective,
    denoising_problem_objective_apply,
    isotropic_two_dimensional_total_variation_formula]
  simp [id]

namespace IsotropicTwoDimensionalTotalVariation

section

variable {m n : ℕ}

/-- The isotropic total-variation denoising objective is the pointwise sum of its
quadratic data fidelity and the finite sum of scaled diagonal components. -/
theorem denoising_fits_dual_block_model
    (d : Matrix (Fin m) (Fin n) ℝ) (lam : PosReal) :
    two_dimensional_total_variation_denoising_objective
        isotropic_two_dimensional_total_variation d lam =
      denoising_data_fidelity d +
        finite_sum_objective
          (fun i x ↦ (((lam : ℝ) * isotropic_diagonal_component m n i x : ℝ) : EReal)) := by
  ext x
  change ((‖x - d‖ ^ (2 : ℕ) / 2 : ℝ) : EReal) +
      ↑((lam : ℝ) * isotropic_two_dimensional_total_variation x) =
    denoising_data_fidelity d x +
      finite_sum_objective
        (fun i x ↦ (((lam : ℝ) * isotropic_diagonal_component m n i x : ℝ) : EReal)) x
  rw [finite_sum_objective_apply,
    isotropic_two_dimensional_total_variation_eq_sum_diagonal_components,
    Fin.sum_univ_three, Fin.sum_univ_three, mul_add, mul_add,
    EReal.coe_add, EReal.coe_add]
  rfl

/-- Pointwise, the isotropic denoising objective is the quadratic residual term
plus the three scaled diagonal total-variation components. -/
theorem denoising_fits_dual_block_model_apply
    (d x : Matrix (Fin m) (Fin n) ℝ) (lam : PosReal) :
    two_dimensional_total_variation_denoising_objective
        isotropic_two_dimensional_total_variation d lam x =
      ((‖x - d‖ ^ (2 : ℕ) / 2 : ℝ) : EReal) +
        ∑ i : Fin 3,
          ↑((lam : ℝ) * isotropic_diagonal_component m n i x) := by
  rw [denoising_fits_dual_block_model]
  change ((‖x - d‖ ^ (2 : ℕ) / 2 : ℝ) : EReal) +
      finite_sum_objective
        (fun i y ↦ (((lam : ℝ) * isotropic_diagonal_component m n i y : ℝ) : EReal)) x =
    ((‖x - d‖ ^ (2 : ℕ) / 2 : ℝ) : EReal) +
      ∑ i : Fin 3, ↑((lam : ℝ) * isotropic_diagonal_component m n i x)
  rw [finite_sum_objective_apply]

end

end IsotropicTwoDimensionalTotalVariation

end
