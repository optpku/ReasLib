/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.EReal.Basic
public import ReasLib.Data.Real.Positive

/-!
# Quadratic-affine proximal objective for ADPMM

The ADPMM proximal objective adds three terms to an extended-real penalty
`h`. These are the quadratic penalty `(ρ / 2) ‖L u‖²`, the quadratic form
`(1 / 2) ⟪u, P u⟫`, and the linear term `⟪a, u⟫`. The parameter `ρ` is
positive.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 15.
-/

@[expose] public section

noncomputable section

universe u v

variable {E : Type u} {F : Type v}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The quadratic-affine perturbation of `h` with positive penalty parameter `ρ` is
`u ↦ h(u) + (ρ / 2) ‖L u‖² + (1 / 2) ⟪u, P u⟫ + ⟪a, u⟫`. -/
def adpmm_proximal_objective
    (ρ : PosReal)
    (h : E → EReal) (L : E →ₗ[ℝ] F) (P : E →ₗ[ℝ] E) (a : E) :
    E → EReal :=
  fun u ↦
    h u +
      ((((ρ : ℝ) / 2) * ‖L u‖ ^ (2 : ℕ) : ℝ) : EReal) +
        ((((1 : ℝ) / 2) * inner ℝ u (P u) : ℝ) : EReal) +
          ((inner ℝ a u : ℝ) : EReal)

/-- Evaluating `adpmm_proximal_objective` gives
`h(u) + (ρ / 2) ‖L u‖² + (1 / 2) ⟪u, P u⟫ + ⟪a, u⟫`. -/
@[simp] theorem adpmm_proximal_objective_apply
    (ρ : PosReal)
    (h : E → EReal) (L : E →ₗ[ℝ] F) (P : E →ₗ[ℝ] E) (a : E) (u : E) :
    adpmm_proximal_objective ρ h L P a u =
      h u +
        ((((ρ : ℝ) / 2) * ‖L u‖ ^ (2 : ℕ) : ℝ) : EReal) +
          ((((1 : ℝ) / 2) * inner ℝ u (P u) : ℝ) : EReal) +
            ((inner ℝ a u : ℝ) : EReal) :=
  rfl

