/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Calculus.Gradient.LineDeriv

/-!
# Directional derivatives and gradients

In a real Hilbert space, line derivatives of real-valued functions are given by
pairing the gradient with the line direction.
-/

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/- vogel | Chap02.Prop_2_34 | ComputationalMethodsInverseProblems_Vogel_2002.Chap02.Prop_2_34
Proposition 2.34. If `J : H → ℝ` is Fréchet differentiable at `f`, then for every
`h : H` the map `τ ↦ J (f + τ • h)` is differentiable at `0` with derivative
`inner ℝ (gradient J f) h`. -/
#check (_root_.DifferentiableAt.hasDerivAt_line_inner_gradient :
  ∀ (J : H → ℝ) (f h : H), DifferentiableAt ℝ J f →
    HasDerivAt (fun τ : ℝ ↦ J (f + τ • h)) (inner ℝ (gradient J f) h) 0)

/- A gradient witness identifies the line derivative of `J` at `f` in direction `h`
with `inner ℝ g h`. -/
#check (_root_.HasGradientAt.hasLineDerivAt :
  ∀ {J : H → ℝ} {f g : H}, HasGradientAt J g f →
    ∀ h : H, HasLineDerivAt ℝ J (inner ℝ g h) f h)

/- Under differentiability at `f`, the line derivative of `J` in direction `h` is
`inner ℝ (gradient J f) h`. -/
#check (_root_.DifferentiableAt.lineDeriv_eq_inner_gradient :
  ∀ (J : H → ℝ) (f h : H), DifferentiableAt ℝ J f →
    lineDeriv ℝ J f h = inner ℝ (gradient J f) h)
