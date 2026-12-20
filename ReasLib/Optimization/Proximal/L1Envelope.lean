/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Proximal.L1
public import ReasLib.Optimization.Proximal.SeparableEnvelope
public import ReasLib.Optimization.Proximal.NormHuber

/-!
# The Moreau envelope of the ℓ¹ norm

On a finite Euclidean product, the ℓ¹ norm is the sum of coordinatewise
absolute values. The quadratic in the Moreau objective splits over the same
coordinates, so the envelope is the sum of scalar absolute-value envelopes.
These are Huber functions with parameter `μ`, giving the same finite sum
as an equality in `EReal` and after applying `EReal.toReal`.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 6.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The Moreau envelope of the finite-product `ℓ¹` penalty `x ↦ ‖x‖₁ = ∑ i |x_i|` splits as the
sum of the coordinatewise Moreau envelopes of the scalar absolute-value penalty `t ↦ |t|`. -/
theorem moreau_envelope_l1_sum_eq_sum_coordinate_moreau
    (μ : PosReal) (x : EuclideanSpace ℝ ι) :
    M[μ, fun y : EuclideanSpace ℝ ι ↦ (EuclideanSpace.l1Norm y : EReal)] x = ∑ i, M[μ, absolute_value_penalty 1] (x i) := by
  have hl1 :
      (fun y : EuclideanSpace ℝ ι ↦ (EuclideanSpace.l1Norm y : EReal)) = PiLp.separableSum (fun _ : ι ↦ absolute_value_penalty 1) := by
    funext y
    simpa using (separableSum_absolute_value_penalty_eq_l1_norm_penalty 1 y).symm
  rw [hl1]
  exact moreau_envelope_separableSum_eq_sum
    (fun _ : ι ↦ absolute_value_penalty 1)
    (fun _ ↦ ⟨0, by simp [mem_effective_domain]⟩)
    μ x

/-- For the finite-product `ℓ¹` penalty `f(x) = ‖x‖₁`, the Moreau envelope is the sum of scalar
Huber values on the coordinates. -/
theorem moreau_envelope_l1_sum_eq_sum_huber
    (μ : PosReal) (x : EuclideanSpace ℝ ι) :
    M[μ, fun y : EuclideanSpace ℝ ι ↦ (EuclideanSpace.l1Norm y : EReal)] x = ∑ i, (huber_function μ (x i) : EReal) := by
  rw [moreau_envelope_l1_sum_eq_sum_coordinate_moreau]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  simpa [absolute_value_penalty, norm_penalty] using
    (show M[μ, norm_penalty 1] (x i) = ((huber_function μ (x i) : ℝ) : EReal) from
      congrFun (moreau_envelope_norm_penalty_eq_huber_function μ) (x i))

/-- Applying `EReal.toReal` to the finite-product `ℓ¹` Moreau-envelope identity yields the
real-valued Huber expansion `M_f^μ(x) = ∑ i, huber_function μ (x_i)`. -/
theorem moreau_envelope_l1_sum_toReal_eq_sum_huber
    (μ : PosReal) (x : EuclideanSpace ℝ ι) :
    (M[μ, fun y : EuclideanSpace ℝ ι ↦ (EuclideanSpace.l1Norm y : EReal)] x).toReal = ∑ i, huber_function μ (x i) := by
  have hx : M[μ, fun y : EuclideanSpace ℝ ι ↦ (EuclideanSpace.l1Norm y : EReal)] x = ∑ i, (huber_function μ (x i) : EReal) := by
    simpa using moreau_envelope_l1_sum_eq_sum_huber μ x
  have hsum :
      (∑ i, (huber_function μ (x i) : EReal)) = (((∑ i, huber_function μ (x i) : ℝ) : EReal)) := by
    simpa using (ereal_coe_sum Finset.univ (fun i : ι ↦ huber_function μ (x i))).symm
  rw [hx, hsum]
  simp

end
