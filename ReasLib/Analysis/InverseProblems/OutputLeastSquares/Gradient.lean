/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.OutputLeastSquares
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Gradient of regularized output least squares

The forward output is the composition of a differentiable state map with a
continuous linear observation operator. A gradient coordinate pairs the observed
state derivative in the corresponding basis direction with the residual and adds
the weighted penalty gradient coordinate. With complete real inner product state
and observation spaces, the adjoint of the observation operator moves this pairing
to the state space.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 6.
-/

public section

namespace OutputLeastSquares

universe u v

variable {U : Type u} {Y : Type v}

noncomputable section

/-- For a state map and penalty differentiable at `q`, the directional derivative of
the regularized output least-squares objective is the observed state derivative
paired with the residual, plus the weighted directional derivative of the penalty. -/
private theorem fderiv_objective_apply
    {n : ℕ} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y]
    (C : U →L[ℝ] Y) (solve : EuclideanSpace ℝ (Fin n) → U) (d : Y)
    (J : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ)
    {q v : EuclideanSpace ℝ (Fin n)}
    (hsolve : DifferentiableAt ℝ solve q) (hJ : DifferentiableAt ℝ J q) :
    fderiv ℝ (objective (C ∘ solve) d J α) q v =
      inner ℝ (C ((fderiv ℝ solve q) v)) (C (solve q) - d) +
        α * fderiv ℝ J q v := by
  have hparam :
      HasFDerivAt (C ∘ solve) (C.comp (fderiv ℝ solve q)) q :=
    -- The observation map inherits the state derivative by composition with `C`.
    C.hasFDerivAt.comp q hsolve.hasFDerivAt
  have hresSq :
      HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖C (solve x) - d‖ ^ 2)
        (2 • (innerSL ℝ (C (solve q) - d)).comp
          (C.comp (fderiv ℝ solve q))) q := by
    -- Differentiate the squared residual by chaining the observation map with `‖·‖^2`.
    simpa using (hparam.sub_const d).norm_sq
  have hres :
      HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin n) ↦
          (1 / 2 : ℝ) * ‖C (solve x) - d‖ ^ 2)
        ((innerSL ℝ (C (solve q) - d)).comp
          (C.comp (fderiv ℝ solve q))) q := by
    -- Scale the squared-residual derivative by `1 / 2` and simplify the factor `2`.
    have hresHalf :
        HasFDerivAt
          (fun x : EuclideanSpace ℝ (Fin n) ↦
            (1 / 2 : ℝ) * ‖C (solve x) - d‖ ^ 2)
          (((1 / 2 : ℝ)) •
            (2 • (innerSL ℝ (C (solve q) - d)).comp
              (C.comp (fderiv ℝ solve q)))) q :=
      hresSq.const_mul (1 / 2 : ℝ)
    exact hresHalf.congr_fderiv <| by
      ext w
      simp only [smul_apply, two_smul, add_apply, smul_eq_mul]
      ring
  have hobj :
      HasFDerivAt (objective (C ∘ solve) d J α)
        (((innerSL ℝ (C (solve q) - d)).comp
            (C.comp (fderiv ℝ solve q))) +
          α • fderiv ℝ J q) q := by
    -- Differentiate the residual and regularizer separately, then reassemble the objective.
    refine (hres.add (hJ.hasFDerivAt.const_mul α)).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun x => by
      simp [objective_apply]
  -- Evaluate the computed Fréchet derivative on the requested direction.
  calc
    fderiv ℝ (objective (C ∘ solve) d J α) q v =
        ((((innerSL ℝ (C (solve q) - d)).comp
            (C.comp (fderiv ℝ solve q))) +
          α • fderiv ℝ J q) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) v := by
      simpa using congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L v) hobj.fderiv
    _ =
        inner ℝ (C (solve q) - d) (C ((fderiv ℝ solve q) v)) +
          α * fderiv ℝ J q v := by
      simp [add_apply, ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply,
        inner_sub_left]
    _ =
        inner ℝ (C ((fderiv ℝ solve q) v)) (C (solve q) - d) +
          α * fderiv ℝ J q v := by
      rw [real_inner_comm]

/-- If `solve` and `J` are differentiable at `q`, the `i`th gradient coordinate of the
regularized output least-squares objective pairs the state derivative along the
`i`th Euclidean basis vector, observed through `C`, with the residual `C (solve q) - d`,
and adds the penalty gradient coordinate weighted by `α`. -/
theorem gradient_apply_eq_inner_observation
    {n : ℕ} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y]
    (C : U →L[ℝ] Y) (solve : EuclideanSpace ℝ (Fin n) → U) (d : Y)
    (J : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ)
    {q : EuclideanSpace ℝ (Fin n)}
    (hsolve : DifferentiableAt ℝ solve q) (hJ : DifferentiableAt ℝ J q)
    (i : Fin n) :
    gradient (objective (C ∘ solve) d J α) q i =
      inner ℝ (C ((fderiv ℝ solve q) (EuclideanSpace.single i (1 : ℝ))))
        (C (solve q) - d) + α * gradient J q i := by
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
  -- Rewrite the target coordinate as the directional derivative along the `i`th basis vector.
  calc
    gradient (objective (C ∘ solve) d J α) q i =
        fderiv ℝ (objective (C ∘ solve) d J α) q e := by
      calc
        gradient (objective (C ∘ solve) d J α) q i =
            inner ℝ (gradient (objective (C ∘ solve) d J α) q) e := by
          simpa [e] using
            (EuclideanSpace.inner_single_right i (1 : ℝ)
              (gradient (objective (C ∘ solve) d J α) q)).symm
        _ = fderiv ℝ (objective (C ∘ solve) d J α) q e := by
          exact inner_gradient_left
            (f := objective (C ∘ solve) d J α) (x := q) (y := e)
    _ =
        inner ℝ (C ((fderiv ℝ solve q) e))
          (C (solve q) - d) +
          α * fderiv ℝ J q e := by
      -- Invoke the directional-derivative formula for the objective.
      simpa [e] using fderiv_objective_apply C solve d J α hsolve hJ (v := e)
    _ =
        inner ℝ (C ((fderiv ℝ solve q) (EuclideanSpace.single i (1 : ℝ))))
          (C (solve q) - d) +
          α * gradient J q i := by
      -- Convert the regularizer directional derivative back into the `i`th gradient coordinate.
      have hgradJ : fderiv ℝ J q e = gradient J q i := by
        calc
          fderiv ℝ J q e = inner ℝ (gradient J q) e := by
            exact (inner_gradient_left (f := J) (x := q) (y := e)).symm
          _ = gradient J q i := by
            simpa [e] using EuclideanSpace.inner_single_right i (1 : ℝ) (gradient J q)
      rw [hgradJ]

/-- For complete real inner product state and observation spaces and maps `solve` and
`J` differentiable at `q`, the `i`th gradient coordinate of the regularized output
least-squares objective pairs the state derivative along the `i`th Euclidean basis
vector with the adjoint residual `C.adjoint (C (solve q) - d)`, and adds the penalty
gradient coordinate weighted by `α`. -/
theorem gradient_apply_eq_inner_adjoint
    {n : ℕ} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (C : U →L[ℝ] Y) (solve : EuclideanSpace ℝ (Fin n) → U) (d : Y)
    (J : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ)
    {q : EuclideanSpace ℝ (Fin n)}
    (hsolve : DifferentiableAt ℝ solve q) (hJ : DifferentiableAt ℝ J q)
    (i : Fin n) :
    gradient (objective (C ∘ solve) d J α) q i =
      inner ℝ ((fderiv ℝ solve q) (EuclideanSpace.single i (1 : ℝ)))
        (C.adjoint (C (solve q) - d)) + α * gradient J q i := by
  rw [gradient_apply_eq_inner_observation C solve d J α hsolve hJ i]
  rw [ContinuousLinearMap.adjoint_inner_right]

end

end OutputLeastSquares
