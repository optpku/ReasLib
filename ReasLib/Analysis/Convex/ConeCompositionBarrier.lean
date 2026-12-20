/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.NNReal.Defs

/-!
# The cone composition barrier

`coneCompositionBarrier F Φ ξ β` adds the inner barrier `F x`, weighted
by `β³` for a nonnegative parameter `β`, to the potential `Φ (ξ x, z)`.
The map `ξ` acts on the first coordinate and leaves the second coordinate
available to the outer potential.

## References

* Yurii Nesterov, *Lectures on Convex Optimization*, second edition (2018), Chapter 5.
-/

@[expose] public section

noncomputable section

universe u v w

variable {E₁ : Type u} {E₂ : Type v} {E₃ : Type w}

/-- The composed barrier on the product space evaluates the outer function `Φ` at
`(ξ x, z)` and adds the inner function `F x` weighted by the cube of the
nonnegative compatibility parameter `β`. -/
def coneCompositionBarrier
    (F : E₁ → ℝ) (Φ : E₂ × E₃ → ℝ) (ξ : E₁ → E₂) (β : NNReal) : E₁ × E₃ → ℝ :=
  fun p ↦ Φ (ξ p.1, p.2) + ((β : ℝ) ^ 3) * F p.1

/-- At `(x, z)`, the composed barrier is `Φ (ξ x, z) + (β : ℝ)^3 * F x`. -/
@[simp] theorem coneCompositionBarrier_apply
    (F : E₁ → ℝ) (Φ : E₂ × E₃ → ℝ) (ξ : E₁ → E₂) (β : NNReal) (x : E₁) (z : E₃) :
    coneCompositionBarrier F Φ ξ β (x, z) = Φ (ξ x, z) + ((β : ℝ) ^ 3) * F x :=
  rfl
