/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Calculus.Gateaux
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Gâteaux differentiability of the norm at the origin

The right-hand directional derivative of the norm at zero in direction `y` is `‖y‖`.
The directions `y` and `-y` give the same positive value when `y` is nonzero, so
these derivatives cannot be represented by a continuous linear functional. Thus the
norm on a nontrivial real inner-product space is not Gâteaux differentiable at zero.
-/

public section

open scoped Topology

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- In a real inner-product space, the right-hand directional difference quotients of the norm
at the origin in direction `y` converge to `‖y‖`. -/
theorem tendsto_norm_directional_quotient_at_zero (y : H) :
    Filter.Tendsto
      (fun α : ℝ ↦ (‖(0 : H) + α • y‖ - ‖(0 : H)‖) / α)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ‖y‖) := by
  have hEq :
      (fun α : ℝ ↦ (‖(0 : H) + α • y‖ - ‖(0 : H)‖) / α) =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
        fun _ : ℝ ↦ ‖y‖ := by
    filter_upwards [self_mem_nhdsWithin] with α hα
    have hαpos : 0 < α := hα
    rw [norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg hαpos.le]
    field_simp [hαpos.ne']
  exact tendsto_const_nhds.congr' hEq.symm

/-- The norm is not Gâteaux differentiable at the origin of a nontrivial real inner-product
space. -/
theorem not_gateauxDifferentiableAt_norm_zero [Nontrivial H] :
    ¬ GateauxDifferentiableAt (fun y : H ↦ ‖y‖) (0 : H) := by
  intro h
  rcases h with ⟨A, hA⟩
  obtain ⟨y, hy⟩ := exists_ne (0 : H)
  have hnorm_y :
      Filter.Tendsto (fun α : ℝ ↦ (1 / α) * (‖(0 : H) + α • y‖ - ‖(0 : H)‖))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ‖y‖) := by
    simpa [one_div, div_eq_mul_inv, mul_comm] using
      tendsto_norm_directional_quotient_at_zero y
  have hAy : A y = ‖y‖ :=
    tendsto_nhds_unique (hA.tendsto_directionalDifferenceQuotient y) hnorm_y
  have hnorm_neg :
      Filter.Tendsto (fun α : ℝ ↦ (1 / α) * (‖(0 : H) + α • (-y)‖ - ‖(0 : H)‖))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds ‖y‖) := by
    simpa [norm_neg, one_div, div_eq_mul_inv, mul_comm] using
      tendsto_norm_directional_quotient_at_zero (-y)
  have hAneg : A (-y) = ‖y‖ :=
    tendsto_nhds_unique (hA.tendsto_directionalDifferenceQuotient (-y)) hnorm_neg
  have hypos : 0 < ‖y‖ := norm_pos_iff.2 hy
  have : -‖y‖ = ‖y‖ := by
    calc
      -‖y‖ = A (-y) := by rw [map_neg, hAy]
      _ = ‖y‖ := hAneg
  linarith

/-- No continuous linear functional can realize all one-sided directional derivatives of the norm at
the origin on a nontrivial real inner-product space. Equivalently, the norm is not Gâteaux
differentiable there. -/
theorem not_exists_norm_directional_derivative_at_zero [Nontrivial H] :
    ¬ ∃ A : H →L[ℝ] ℝ,
      ∀ y : H,
        Filter.Tendsto
          (fun α : ℝ ↦ (‖(0 : H) + α • y‖ - ‖(0 : H)‖) / α)
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (A y)) := by
  intro h
  rcases h with ⟨A, hA⟩
  have hnot : ¬ GateauxDifferentiableAt (fun y : H ↦ ‖y‖) (0 : H) :=
    not_gateauxDifferentiableAt_norm_zero
  apply hnot
  refine ⟨A, ?_⟩
  rw [hasGateauxDerivativeAt_iff_tendsto_directionalDifferenceQuotient]
  intro y
  simpa [one_div, div_eq_mul_inv, mul_comm] using hA y
