/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Applications.Tikhonov.Calculus

/-!
# Example 2.36. Calculus of the Tikhonov functional

The Tikhonov functional with the half-identity penalty is quadratic along affine lines.
Its directional and Fréchet derivatives determine the gradient through the Riesz map.
-/

universe u v

variable {H1 : Type u} [NormedAddCommGroup H1] [InnerProductSpace ℝ H1]

/- The half-scaled identity penalty is half the squared norm. -/
#check (_root_.halfScaledId_inner_eq_half_normSq :
  ∀ (x : H1), inner ℝ (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ H1) x) x = ‖x‖ ^ 2 / 2)

variable [CompleteSpace H1]
variable {H2 : Type v} [NormedAddCommGroup H2] [InnerProductSpace ℝ H2] [CompleteSpace H2]

/- vogel | Chap02.Example_2_36 | ComputationalMethodsInverseProblems_Vogel_2002.Chap02.Example_2_36
The Hilbert-space Tikhonov functional expands along the line `τ ↦ f + τ • h`
into constant, linear, and quadratic terms.
-/
#check (ContinuousLinearMap.tikhonovFunctional_half_id_line_expansion :
  ∀ (K : H1 →L[ℝ] H2) (g : H2) (α : ℝ) (f h : H1) (τ : ℝ),
    K.tikhonovFunctional ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ H1) g α (f + τ • h) =
      (‖K f - g‖ ^ 2 + α * ‖f‖ ^ 2) / 2 +
        (τ / 2) *
          (inner ℝ (K f - g) (K h) + inner ℝ (K h) (K f - g) +
            α * inner ℝ f h + α * inner ℝ h f) +
        (τ ^ 2 / 2) * (‖K h‖ ^ 2 + α * ‖h‖ ^ 2))

/- The derivative at `τ = 0` along the line `τ ↦ f + τ • h` is
`inner ℝ (K f - g) (K h) + α * inner ℝ f h`. -/
#check (ContinuousLinearMap.hasDerivAt_tikhonovFunctional_half_id_line_zero :
  ∀ (K : H1 →L[ℝ] H2) (g : H2) (α : ℝ) (f h : H1),
    HasDerivAt
      (fun τ : ℝ ↦ K.tikhonovFunctional ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ H1) g α
        (f + τ • h))
      (inner ℝ (K f - g) (K h) + α * inner ℝ f h) 0)

/- The Fréchet derivative is the sum of the residual and weighted penalty functionals. -/
#check (ContinuousLinearMap.hasFDerivAt_tikhonovFunctional_half_id :
  ∀ (K : H1 →L[ℝ] H2) (g : H2) (α : ℝ) (f : H1),
    HasFDerivAt
      (K.tikhonovFunctional ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ H1) g α)
      (((innerSL ℝ (K f - g)).comp K) + α • innerSL ℝ f) f)

/- The gradient has the operator form
`(K.adjoint.comp K + α • ContinuousLinearMap.id ℝ H1) f - K.adjoint g`. -/
#check (ContinuousLinearMap.gradient_tikhonovFunctional_half_id :
  ∀ (K : H1 →L[ℝ] H2) (g : H2) (α : ℝ) (f : H1),
    gradient (K.tikhonovFunctional ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ H1) g α) f =
      (K.adjoint.comp K + α • ContinuousLinearMap.id ℝ H1) f - K.adjoint g)

/- The Fréchet derivative is the Riesz functional represented by the operator-form gradient. -/
#check (ContinuousLinearMap.fderiv_tikhonovFunctional_half_id :
  ∀ (K : H1 →L[ℝ] H2) (g : H2) (α : ℝ) (f : H1),
    fderiv ℝ (K.tikhonovFunctional ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ H1) g α) f =
      (InnerProductSpace.toDual ℝ H1)
        ((K.adjoint.comp K + α • ContinuousLinearMap.id ℝ H1) f - K.adjoint g))
