/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace
public import ReasLib.Optimization.Proximal.Separable
public import ReasLib.Optimization.Proximal.Scalar.AbsoluteValue

/-!
# Proximal mapping of the ℓ¹ penalty

On a finite Euclidean product, the penalty `λ ‖x‖₁` is the sum of the
scalar penalties `λ |xᵢ|`. For `λ ≥ 0`, the proximal set is a singleton
obtained by soft thresholding each coordinate. This shrinks its magnitude
by `λ` down to a minimum of zero and preserves its sign when it is nonzero.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 6.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- For every real coefficient `λ`, the separable sum of the scalar penalties `t ↦ λ |t|`
is the Euclidean `ℓ¹` regularizer `x ↦ λ ‖x‖₁` on a finite product, specializing to `ℝ^n`
when `ι = Fin n`. -/
theorem separableSum_absolute_value_penalty_eq_l1_norm_penalty
    (lam : ℝ) (x : EuclideanSpace ℝ ι) :
    separableSum (fun _ : ι ↦ absolute_value_penalty lam) x = ((lam * EuclideanSpace.l1Norm x : ℝ) : EReal) := by
  rw [separableSum, EuclideanSpace.l1Norm_eq_sum_abs]
  simp only [absolute_value_penalty_apply]
  have hsum :
      (∑ i, ((lam * |x i| : ℝ) : EReal)) = ((∑ i, lam * |x i| : ℝ) : EReal) := by
    classical
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
        simpa [hi, EReal.coe_add] using
          congrArg (fun t : EReal ↦ (((lam * |x i| : ℝ) : EReal) + t)) ih
  calc
    (∑ i, ((lam * |x i| : ℝ) : EReal)) = ((∑ i, lam * |x i| : ℝ) : EReal) := hsum
    _ = ((lam * ∑ i, |x i| : ℝ) : EReal) := by
      congr 1
      simpa using (Finset.mul_sum Finset.univ (fun i : ι ↦ |x i|) lam).symm

/-- For a nonnegative coefficient `λ`, the proximal mapping of the Euclidean `ℓ¹`
regularizer `x ↦ λ ‖x‖₁` on a finite Euclidean product is the singleton obtained by
coordinatewise soft thresholding, specializing to `ℝ^n` when `ι = Fin n`. -/
theorem prox_euclidean_l1_eq_singleton_softThreshold
    {lam : ℝ} (hlam : 0 ≤ lam) (x : EuclideanSpace ℝ ι) :
    prox[fun y : EuclideanSpace ℝ ι ↦ ((lam * EuclideanSpace.l1Norm y : ℝ) : EReal)] x =
      {softThreshold lam x} := by
  have hproper_abs : IsProperExtendedRealFunction (absolute_value_penalty lam) := by
    refine ⟨?_, ?_⟩
    · intro t
      simpa [absolute_value_penalty_apply, EReal.coe_mul] using EReal.coe_ne_bot (lam * |t|)
    · refine ⟨0, ?_⟩
      rw [mem_effective_domain]
      simp [absolute_value_penalty_apply]
  have hpen :
      (PiLp.separableSum (fun _ : ι ↦ absolute_value_penalty lam) : EuclideanSpace ℝ ι → EReal) =
        fun y : EuclideanSpace ℝ ι ↦ ((lam * EuclideanSpace.l1Norm y : ℝ) : EReal) :=
    funext (separableSum_absolute_value_penalty_eq_l1_norm_penalty lam)
  simpa [hpen] using
    (prox_separableSum_eq_singleton_iff_coordinatewise
      (fun _ : ι ↦ absolute_value_penalty lam)
      (fun _ ↦ hproper_abs)
      x
      (softThreshold lam x)).2
      (fun i ↦ by
        simpa using prox_absolute_value_penalty_eq_singleton_soft_thresholding lam hlam (x i))
