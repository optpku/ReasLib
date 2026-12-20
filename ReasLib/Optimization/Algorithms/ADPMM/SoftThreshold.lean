/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADPMM.LinearComposite
public import ReasLib.Optimization.Proximal.L1

/-!
# Soft thresholding in linear-composite AD-LPMM

For a nonnegative weight `λ` on the Euclidean ℓ¹ norm, the primal proximal
step applies coordinatewise soft thresholding at `λ / α` to the linearized
center, where `α` is the positive step parameter. The formula gives a member
of the AD-LPMM update for the constraint `A x - z = 0` by identifying the
proximal set with the singleton containing that thresholded point.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 15.
-/

@[expose] public section

noncomputable section

namespace ADPMM

variable {ι Y : Type*} [Fintype ι]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The weighted Euclidean ℓ¹ update for linear-composite AD-LPMM soft-thresholds the
linearized primal center at `λ / α`, with positive penalty `ρ` and step parameter `α`. -/
def softThresholdXUpdate (A : EuclideanSpace ℝ ι →ₗ[ℝ] Y) (ρ α : PosReal) (lam : NNReal)
    (xk : EuclideanSpace ℝ ι) (zk yk : Y) : EuclideanSpace ℝ ι :=
  softThreshold ((lam : ℝ) / (α : ℝ))
    (xk - ((ρ / α : PosReal) : ℝ) • A.adjoint (A xk - zk + (1 / (ρ : ℝ)) • yk))

/-- At every positive step parameter `α`, the weighted soft-threshold update belongs to the
AD-LPMM primal proximal step for the constraint `A x - z = 0`. -/
theorem softThresholdXUpdate_mem (A : EuclideanSpace ℝ ι →ₗ[ℝ] Y) (ρ α : PosReal) (lam : NNReal)
    (xk : EuclideanSpace ℝ ι) (zk yk : Y) :
    softThresholdXUpdate A ρ α lam xk zk yk ∈
      adlpmm_x_step (fun x ↦ (((lam : ℝ) * EuclideanSpace.l1Norm x : ℝ) : EReal))
        ρ α A (-LinearMap.id) 0 xk zk yk := by
  have hscale :
      ((((1 / α : PosReal) : EReal) •
        (fun x : EuclideanSpace ℝ ι ↦ (((lam : ℝ) * EuclideanSpace.l1Norm x : ℝ) : EReal))) :
        EuclideanSpace ℝ ι → EReal) =
      fun x ↦ ((((lam : ℝ) / (α : ℝ)) * EuclideanSpace.l1Norm x : ℝ) : EReal) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, PosReal.coe_div, PosReal.coe_one, div_eq_mul_inv,
      one_mul, ← EReal.coe_mul]
    rw [← mul_assoc, mul_comm ((α : ℝ)⁻¹)]
  have hnonneg : 0 ≤ (lam : ℝ) / (α : ℝ) := div_nonneg lam.2 α.2.le
  rw [mem_adlpmm_x_step_linear_composite_iff, hscale,
    prox_euclidean_l1_eq_singleton_softThreshold hnonneg
      (xk - ((ρ / α : PosReal) : ℝ) • A.adjoint (A xk - zk + (1 / (ρ : ℝ)) • yk)),
    Set.mem_singleton_iff]
  rfl

end ADPMM
