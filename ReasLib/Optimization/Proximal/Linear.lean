/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Proximal.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.Ring

/-!
# Proximal mappings of linear and affine functionals

For the functional `u ↦ ⟪a, u⟫` on a real inner product space,
completing the square in the proximal objective gives the unique
minimizer `x - a` at center `x`. Adding a finite constant to the
functional leaves this minimizer in place.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 6.
-/

@[expose] public section

universe u

noncomputable section

open scoped RealInnerProductSpace

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For the linear functional `u ↦ ⟪a, u⟫_ℝ` on a real inner product space, the proximal
mapping at `x` is the singleton `{x - a}`. Equivalently, the proximal operator of this
rank-one functional translates `x` by `-a`. -/
theorem prox_inner_eq_singleton_sub (a x : E) :
    prox[fun u ↦ ((⟪a, u⟫ : ℝ) : EReal)] x = {x - a} := by
  let x' : E := x - a
  let c : ℝ := ⟪a, x⟫ - (1 / 2 : ℝ) * ‖a‖ ^ (2 : ℕ)
  have hobjective (u : E) :
      proximal_objective (fun v ↦ ((⟪a, v⟫ : ℝ) : EReal)) x u =
        ((1 : ℝ) : EReal) * proximal_objective (fun _ ↦ (c : EReal)) x' u + (0 : EReal) := by
    simpa [proximal_objective] using
      (show (((⟪a, u⟫ : ℝ) + (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) : ℝ) : EReal) =
          (((c : ℝ) + (1 / 2 : ℝ) * ‖u - x'‖ ^ (2 : ℕ) : ℝ) : EReal) from by
        exact_mod_cast show
          (⟪a, u⟫ : ℝ) + (1 / 2 : ℝ) * ‖u - x‖ ^ (2 : ℕ) =
            c + (1 / 2 : ℝ) * ‖u - x'‖ ^ (2 : ℕ) by
          dsimp [c, x']
          rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real x a, inner_sub_right]
          rw [real_inner_comm a u, real_inner_comm x a]
          ring)
  calc
    prox[fun u ↦ ((⟪a, u⟫ : ℝ) : EReal)] x = prox[fun _ ↦ (c : EReal)] x' := by
      exact prox_eq_of_proximal_objective_eq_pos_mul_add_const zero_lt_one hobjective
    _ = {x'} := prox_const_eq_singleton c x'
    _ = {x - a} := by simp [x']

/-- For the affine function `u ↦ ⟪a, u⟫_ℝ + b` on a real inner product space, the proximal
mapping at `x` is the singleton `{x - a}`. Adding a finite real constant does not affect
proximal minimizers. -/
theorem prox_inner_add_const_eq_singleton_sub (a x : E) (b : ℝ) :
    prox[fun u ↦ ((⟪a, u⟫ + b : ℝ) : EReal)] x = {x - a} := by
  have hconst :
      prox[fun u ↦ ((⟪a, u⟫ + b : ℝ) : EReal)] x =
        prox[fun u ↦ ((⟪a, u⟫ : ℝ) : EReal)] x := by
    change prox[fun u ↦ (Real.toEReal ∘ innerSL ℝ a) u + (b : EReal)] x =
      prox[Real.toEReal ∘ innerSL ℝ a] x
    simpa [Function.comp, innerSL_apply_apply, EReal.coe_add] using
      congrFun (prox_add_const (Real.toEReal ∘ innerSL ℝ a) b) x
  calc
    prox[fun u ↦ ((⟪a, u⟫ + b : ℝ) : EReal)] x =
        prox[fun u ↦ ((⟪a, u⟫ : ℝ) : EReal)] x := hconst
    _ = {x - a} := prox_inner_eq_singleton_sub a x

end
