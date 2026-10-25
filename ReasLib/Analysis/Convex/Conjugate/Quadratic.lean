/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import ReasLib.Analysis.Convex.Conjugate
public import ReasLib.Analysis.Normed.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Each Fenchel objective value for half the squared norm is bounded above by half the
squared dual norm. -/
lemma quadraticFenchelObjective_le_halfDualNormSq
    (y : Module.Dual ℝ E) (x : E) :
    ((y x : EReal) - ((((1 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ)) : ℝ) : EReal)) ≤
      ((((1 / 2 : ℝ) * dualNorm y ^ (2 : ℕ)) : ℝ) : EReal) := by
  -- First replace the pairing by the dual-norm upper bound and finish with the scalar square
  -- inequality `(‖x‖ - ‖y‖_*)² ≥ 0`.
  have hpair : y x ≤ dualNorm y * ‖x‖ := by
    exact le_trans (le_abs_self _) (abs_apply_le_dual_norm_mul_norm y x)
  have hreal :
      y x - ((1 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ)) ≤
        (1 / 2 : ℝ) * dualNorm y ^ (2 : ℕ) := by
    have hsq : 0 ≤ (‖x‖ - dualNorm y) ^ (2 : ℕ) := sq_nonneg (‖x‖ - dualNorm y)
    nlinarith
  rw [← EReal.coe_sub]
  exact EReal.coe_le_coe hreal

/-- Scaling a unit vector that attains a functional's dual norm by that dual norm gives a
quadratic Fenchel objective value equal to half the squared dual norm. -/
lemma quadraticFenchelObjective_eq_halfDualNormSq_atScaledWitness
    (y : Module.Dual ℝ E) {u : E} (hu_norm : ‖u‖ = 1)
    (hu_dual : y u = dualNorm y) :
    ((y (dualNorm y • u) : EReal) -
        ((((1 / 2 : ℝ) * ‖dualNorm y • u‖ ^ (2 : ℕ)) : ℝ) : EReal)) =
      ((((1 / 2 : ℝ) * dualNorm y ^ (2 : ℕ)) : ℝ) : EReal) := by
  have hdual_nonneg : 0 ≤ dualNorm y := by
    rw [dualNorm_eq_toContinuousLinearMap_norm]
    exact norm_nonneg _
  -- Evaluate both the pairing and the norm on the scaled witness before doing the scalar
  -- arithmetic in `ℝ`.
  have hpair : y (dualNorm y • u) = dualNorm y ^ (2 : ℕ) := by
    rw [map_smul, hu_dual, smul_eq_mul]
    ring
  have hnorm : ‖dualNorm y • u‖ = dualNorm y := by
    rw [norm_smul, hu_norm, Real.norm_of_nonneg hdual_nonneg, mul_one]
  rw [hpair, hnorm, ← EReal.coe_sub]
  have hscalar :
      (dualNorm y ^ (2 : ℕ) - (1 / 2 : ℝ) * dualNorm y ^ (2 : ℕ) : ℝ) =
        (1 / 2 : ℝ) * dualNorm y ^ (2 : ℕ) := by
    ring
  simpa using congrArg (fun t : ℝ ↦ (t : EReal)) hscalar

/-- On a finite-dimensional real normed space, the Fenchel conjugate of half the squared norm
is half the squared dual norm on the algebraic dual. -/
theorem half_squared_norm_conjugate_eq_half_dualNorm_sq
    (y : Module.Dual ℝ E) :
    conjugate_function (fun x : E ↦ ((((1 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ)) : ℝ) : EReal)) y =
      ((((1 / 2 : ℝ) * dualNorm y ^ (2 : ℕ)) : ℝ) : EReal) := by
  have hdual_nonneg : 0 ≤ dualNorm y := by
    rw [dualNorm_eq_toContinuousLinearMap_norm]
    exact norm_nonneg _
  rw [conjugate_function_apply]
  apply le_antisymm
  · -- The quadratic Fenchel objective is pointwise bounded by `(1 / 2) * ‖y‖_*²`.
    refine sSup_le ?_
    rintro _ ⟨x, rfl⟩
    exact quadraticFenchelObjective_le_halfDualNormSq y x
  · by_cases hy0 : dualNorm y = 0
    · -- When `‖y‖_* = 0`, the origin already realizes the target value.
      refine le_sSup ?_
      refine ⟨0, ?_⟩
      simp [hy0]
    · -- Otherwise, scale a unit vector that attains the dual norm.
      have hypos : 0 < dualNorm y := lt_of_le_of_ne hdual_nonneg (Ne.symm hy0)
      obtain ⟨u, hu_norm, hu_dual⟩ := exists_unitDualNormWitnessOfPos y hypos
      refine le_sSup ?_
      exact ⟨dualNorm y • u,
        quadraticFenchelObjective_eq_halfDualNormSq_atScaledWitness y hu_norm hu_dual⟩

end

section

open InnerProductSpace (toDualMap)

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional real inner product space, half the squared norm is its own
Fenchel conjugate under the inner product pairing. -/
theorem conjugate_function_primal_half_squared_norm_eq_half_norm_sq
    (x : E) :
    conjugate_function_primal
      (fun z : E ↦ ((((1 / 2 : ℝ) * ‖z‖ ^ (2 : ℕ)) : ℝ) : EReal)) x =
      ((((1 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ)) : ℝ) : EReal) := by
  rw [conjugate_function_primal_apply]
  have hnorm :
      dualNorm ((toDualMap ℝ E x : StrongDual ℝ E) : Module.Dual ℝ E) = ‖x‖ := by
    rw [dualNorm_coeStrongDual_eq_norm]
    exact (toDualMap ℝ E).norm_map x
  simpa only [hnorm] using
    half_squared_norm_conjugate_eq_half_dualNorm_sq
      ((toDualMap ℝ E x : StrongDual ℝ E) : Module.Dual ℝ E)

end
