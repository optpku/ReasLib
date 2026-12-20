/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian
public import ReasLib.Analysis.Calculus.Gradient.ProdSlice

/-!
# Second derivative blocks of Hilbert space and scalar slices

For a real-valued function on a product `E × ℝ`, the first diagonal block is the
operator Hessian of the Hilbert space slice with the scalar coordinate fixed.
The mixed block differentiates the gradient of that slice in the scalar coordinate.
The scalar diagonal block is the second ordinary derivative with the first coordinate
held fixed. The `SecondOrderDerivativeBlocks` scope provides notation for all three.
-/

universe u

@[expose] public section

namespace ReasLib

variable {E : Type u}

section GradientBlocks

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The `yy` block of the second derivative of `f` is the operator Hessian at `y`
of the first-coordinate slice with `t` fixed. -/
noncomputable abbrev prodHessian11 (f : E × ℝ → ℝ) (y : E) (t : ℝ) : E →L[ℝ] E :=
  _root_.hessian (fun y' ↦ f (y', t)) y

/-- The mixed `yt` block differentiates the first-coordinate gradient in the scalar
coordinate at `t`, with `y` fixed. -/
noncomputable abbrev prodHessian12 (f : E × ℝ → ℝ) (y : E) (t : ℝ) : E :=
  deriv (fun t' ↦ _root_.auxiliaryGradient f y t') t

end GradientBlocks

/-- The scalar `tt` block is the second ordinary derivative at `t` of the slice with
`y` fixed. The first coordinate can belong to any type. -/
noncomputable abbrev prodHessian22 (f : E × ℝ → ℝ) (y : E) (t : ℝ) : ℝ :=
  deriv (fun t' ↦ _root_.auxiliaryTimeDerivative f y t') t

end ReasLib

end

public section

namespace SecondOrderDerivativeBlocks

scoped notation:max "h₁₁[" f:arg "](" y:arg ", " t:arg ")" => ReasLib.prodHessian11 f y t
scoped notation:max "h₁₂[" f:arg "](" y:arg ", " t:arg ")" => ReasLib.prodHessian12 f y t
scoped notation:max "h₂₂[" f:arg "](" y:arg ", " t:arg ")" => ReasLib.prodHessian22 f y t

end SecondOrderDerivativeBlocks

variable {E : Type u}

section GradientBlocks

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The `yy` block is the Fréchet derivative at `y` of the first-coordinate gradient
with `t` fixed. -/
@[simp] theorem secondOrderDerivativeBlock11_def (f : E × ℝ → ℝ) (y : E) (t : ℝ) :
    ReasLib.prodHessian11 f y t =
      fderiv ℝ (fun y' ↦ _root_.auxiliaryGradient f y' t) y :=
  _root_.hessian_def (fun y' ↦ f (y', t)) y

/-- The `yt` block is the ordinary derivative at `t` of the first-coordinate gradient
with `y` fixed. -/
@[simp] theorem secondOrderDerivativeBlock12_def (f : E × ℝ → ℝ) (y : E) (t : ℝ) :
    ReasLib.prodHessian12 f y t =
      deriv (fun t' ↦ _root_.auxiliaryGradient f y t') t :=
  rfl

end GradientBlocks

/-- The `tt` block differentiates the scalar auxiliary derivative at `t` in the slice
with `y` fixed. -/
@[simp] theorem secondOrderDerivativeBlock22_def (f : E × ℝ → ℝ) (y : E) (t : ℝ) :
    ReasLib.prodHessian22 f y t =
      deriv (fun t' ↦ _root_.auxiliaryTimeDerivative f y t') t :=
  rfl

end
