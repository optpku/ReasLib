/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Slice derivatives on a product with ℝ

For a real-valued function on `E × ℝ`, where `E` is a complete real inner
product space, `ReasLib.prodSliceDerivatives` pairs the gradient obtained
by fixing the scalar variable with the scalar derivative obtained by fixing
the `E` variable. The projection lemmas recover the two slice derivatives
from the pair.
-/

@[expose] public section

noncomputable section

open scoped Gradient

universe u

variable {E : Type u}

/-- The derivative of the frozen-`y` slice of `f : E × ℝ → ℝ`, evaluated at `t`. -/
abbrev auxiliaryTimeDerivative (f : E × ℝ → ℝ) (y : E) (t : ℝ) : ℝ :=
  deriv (fun t' : ℝ ↦ f (y, t')) t

section Gradient

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On a complete real inner product space, the gradient of the frozen-`t` slice of
`f : E × ℝ → ℝ`, evaluated at `y`. -/
abbrev auxiliaryGradient (f : E × ℝ → ℝ) (y : E) (t : ℝ) : E :=
  ∇ (fun y' : E ↦ f (y', t)) y

namespace ReasLib

/-- The pair of slice derivatives of `f` at `(y, t)`, with the frozen-`t` gradient in the
complete real inner product space first and the frozen-`y` scalar derivative second. -/
abbrev prodSliceDerivatives (f : E × ℝ → ℝ) (y : E) (t : ℝ) : E × ℝ :=
  (auxiliaryGradient f y t, auxiliaryTimeDerivative f y t)

/-- Expanding the pair of slice derivatives gives the frozen-`t` gradient and the frozen-`y`
scalar derivative, in that order. -/
theorem prodSliceDerivatives_def (f : E × ℝ → ℝ) (y : E) (t : ℝ) :
    prodSliceDerivatives f y t = (auxiliaryGradient f y t, auxiliaryTimeDerivative f y t) :=
  rfl

/-- The first component of the pair of slice derivatives is the gradient of the frozen-`t`
slice. -/
@[simp] theorem prodSliceDerivatives_fst (f : E × ℝ → ℝ) (y : E) (t : ℝ) :
    (prodSliceDerivatives f y t).1 = auxiliaryGradient f y t :=
  rfl

/-- The second component of the pair of slice derivatives is the scalar derivative of the
frozen-`y` slice. -/
@[simp] theorem prodSliceDerivatives_snd (f : E × ℝ → ℝ) (y : E) (t : ℝ) :
    (prodSliceDerivatives f y t).2 = auxiliaryTimeDerivative f y t :=
  rfl

end ReasLib

end Gradient
