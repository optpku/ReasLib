/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gradient.Hessian

/-!
# The Newton step equation on a Hilbert space

A displacement is a Newton step for a real-valued functional when the
gradient at the base point plus the Hessian applied to the displacement
vanishes. The module defines this relation on a real Hilbert space and
gives its equivalent form as a linear equation for the displacement.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 3.
-/

public section

noncomputable section

namespace Newton

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- On a real Hilbert space, `IsStep J f s` records the Newton normal equation
`gradient J f + hessian J f s = 0` for the proposed displacement `s` at the base point `f`. -/
@[expose] def IsStep (J : H → ℝ) (f s : H) : Prop :=
  gradient J f + hessian J f s = 0

/-- A displacement `s` is a Newton step for `J` at `f` if and only if the gradient at `f`
plus the Hessian at `f` applied to `s` vanishes. -/
theorem isStep_iff (J : H → ℝ) (f s : H) :
    IsStep J f s ↔ gradient J f + hessian J f s = 0 := by
  -- `IsStep` is defined by the Newton normal equation.
  rfl

/-- `IsIterateSequence J f` means that each increment `f (v + 1) - f v` is a Newton
step for `J` at `f v`. -/
@[expose] def IsIterateSequence (J : H → ℝ) (f : ℕ → H) : Prop :=
  ∀ v : ℕ, IsStep J (f v) (f (v + 1) - f v)

/-- A sequence `f` is a Newton iterate sequence for `J` if and only if each forward
increment is a Newton step at the current point. -/
theorem isIterateSequence_iff (J : H → ℝ) (f : ℕ → H) :
    IsIterateSequence J f ↔ ∀ v : ℕ, IsStep J (f v) (f (v + 1) - f v) := Iff.rfl

end Newton
