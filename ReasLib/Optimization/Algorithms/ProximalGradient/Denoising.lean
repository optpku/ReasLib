/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Applications.Denoising
public import ReasLib.Optimization.Algorithms.ProximalGradient.Dual
public import ReasLib.Optimization.Proximal.Quadratic

/-!
# Primal recovery for identity-map denoising

For the denoising objective with quadratic data fidelity and identity
forward map, completing the square converts the primal argmax at a
dual point `w` into the proximal set of the regularizer at `d + w`,
where `d` is the observed datum.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 12.
-/

@[expose] public section

namespace DenoisingPrimal

universe u
noncomputable section
open scoped RealInnerProductSpace
section
variable {E : Type u}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The identity-forward denoising primal argmax is the proximal set at the shifted datum. -/
-- Unfold the identity-map argmax, negate the objective to obtain an argmin, expand the denoising
-- objective, and complete the square to identify the minimizer set with the proximal objective.
theorem argmax_eq_prox
    (g1 : E → EReal) (d w : E) :
    dual_proximal_gradient_primal_x_argmax
      (denoising_problem_objective d g1 id)
      (LinearMap.id : E →ₗ[ℝ] E)
      w =
      prox[g1] (d + w) := by
  calc
    dual_proximal_gradient_primal_x_argmax
        (denoising_problem_objective d g1 id)
        (LinearMap.id : E →ₗ[ℝ] E)
        w =
      prox[g1 + fun x : E ↦ ((inner ℝ (-w) x : ℝ) : EReal)] d := by
        let φ : E → EReal := fun x ↦ ((inner ℝ x w : ℝ) : EReal) - denoising_problem_objective d g1 id x
        let ψ : E → EReal := proximal_objective (g1 + fun y : E ↦ ((inner ℝ (-w) y : ℝ) : EReal)) d
        have hψ : ψ = fun x : E ↦ -(φ x) := by
          funext x
          let r : EReal := ((((1 / 2 : ℝ) * ‖x - d‖ ^ (2 : ℕ)) : ℝ) : EReal)
          let q : EReal := r + g1 x
          let a : EReal := ((inner ℝ x w : ℝ) : EReal)
          have hr : ((‖x - d‖ ^ (2 : ℕ) / 2 : ℝ) : EReal) = r := by
            change (((‖x - d‖ ^ (2 : ℕ) / 2 : ℝ) : EReal) = (((1 / 2 : ℝ) * ‖x - d‖ ^ (2 : ℕ) : ℝ) : EReal))
            congr 1
            ring
          have hneg : -(a - q) = -a + q := by
            rw [EReal.neg_sub] <;> simp [a, q, r]
          have h1 : ψ x = g1 x + ((inner ℝ (-w) x : ℝ) : EReal) + r := by simp [ψ, r, add_assoc]
          have hF : denoising_problem_objective d g1 id x = q := by
            rw [denoising_problem_objective_apply, hr]
            simp [q, r, add_comm]
          have h2 : g1 x + ((inner ℝ (-w) x : ℝ) : EReal) + r = -a + q := by
            simp [a, q, r, real_inner_comm, add_assoc, add_left_comm, add_comm]
          rw [h1, h2]
          change -a + q = -(a - denoising_problem_objective d g1 id x)
          rw [hF]
          exact hneg.symm
        ext u
        rw [mem_dual_proximal_gradient_primal_x_argmax_iff, mem_proximal_mapping_iff, isMaxOn_univ_iff, isMinOn_univ_iff]
        constructor
        · intro hu v
          have hψu : ψ u = -(φ u) := by simpa using congrFun hψ u
          have hψv : ψ v = -(φ v) := by simpa using congrFun hψ v
          have huv : φ v ≤ φ u := by simpa [φ] using hu v
          change ψ u ≤ ψ v
          rw [hψu, hψv]
          exact EReal.neg_le_neg_iff.2 huv
        · intro hu v
          have hψu : ψ u = -(φ u) := by simpa using congrFun hψ u
          have hψv : ψ v = -(φ v) := by simpa using congrFun hψ v
          have huv := hu v
          change ψ u ≤ ψ v at huv
          rw [hψu, hψv] at huv
          have hφ : φ v ≤ φ u := EReal.neg_le_neg_iff.1 huv
          simpa [φ] using hφ
    _ = prox[g1] (d + w) := by
      have hc : -1 < (0 : ℝ) := by norm_num
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using proximal_mapping_quadratic_perturbation g1 0 hc (-w) d

-- Membership follows by rewriting with the identity-map argmax/proximal-set equality.
/-- Membership in the denoising primal argmax set is equivalent to membership in the shifted proximal set. -/
@[simp] theorem mem_argmax_iff
    {g1 : E → EReal} {d w u : E} :
    u ∈ dual_proximal_gradient_primal_x_argmax
      (denoising_problem_objective d g1 id)
      (LinearMap.id : E →ₗ[ℝ] E)
      w ↔
      u ∈ prox[g1] (d + w) := by
  rw [DenoisingPrimal.argmax_eq_prox]

end
end

end DenoisingPrimal
