/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zhiyan Wang, Yijie Wang, Yunxi Duan, Zaiwen Wen
-/

module

public import ReasLib.Analysis.Convex.Conjugate
public import ReasLib.Analysis.Normed.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ReasLib.Algebra.Order.Ring.Quadratic
import Mathlib.Tactic.FieldSimp

/-!
# Fenchel conjugates of quadratic functions

On a finite-dimensional real normed space, half the squared norm conjugates to
half the squared dual norm. On real coordinate space with the dot product,
half the squared Euclidean norm is the unique fixed point of Fenchel
conjugation. The conjugate of a positive semidefinite quadratic form uses
the pseudoinverse on the range and is positive infinity outside it. For a
symmetric positive definite matrix the formula uses the matrix inverse
everywhere.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 4.
* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Sections 12 and 15.
-/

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

namespace Module.Dual

/-- For positive `L`, every dual evaluation at `h` penalized by the squared signed
unit-sphere supremum of `s - g` is bounded above by `g h + (1 / 2) * L * ‖h‖²`. -/
private lemma quadraticPayoff_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (g : Module.Dual ℝ E) (h : E) (L : ℝ)
    (hL : 0 < L) (s : Module.Dual ℝ E) :
    s h - (1 / (2 * L)) * (Module.Dual.unitSphereSup (s - g)) ^ (2 : ℕ) ≤
      g h + (1 / 2 : ℝ) * L * ‖h‖ ^ (2 : ℕ) := by
  have hpair := apply_le_unitSphereSup_mul_norm (s - g) h
  have hquad := Real.mul_sub_scaled_sq_le (unitSphereSup (s - g)) ‖h‖ L hL
  rw [LinearMap.sub_apply] at hpair
  linarith

/-- Some dual functional achieves at least the completed-square value of the shifted
quadratic payoff. -/
private lemma exists_quadraticPayoff_ge {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (g : Module.Dual ℝ E) (h : E) (L : ℝ)
    (hL : 0 < L) :
    ∃ s : Module.Dual ℝ E,
      g h + (1 / 2 : ℝ) * L * ‖h‖ ^ (2 : ℕ) ≤
        s h - (1 / (2 * L)) * (Module.Dual.unitSphereSup (s - g)) ^ (2 : ℕ) := by
  classical
  by_cases hzero : h = 0
  · refine ⟨g, ?_⟩
    simp [hzero, unitSphereSup_zero]
  · obtain ⟨s0, hs0_le, hs0_pair⟩ :=
      exists_unitSphereSup_le_one_apply_eq_norm (h := h) hzero
    let a : ℝ := L * ‖h‖
    have ha_nonneg : 0 ≤ a := by
      exact mul_nonneg (le_of_lt hL) (norm_nonneg h)
    let sstar : Module.Dual ℝ E := g + a • s0
    refine ⟨sstar, ?_⟩
    have hsstar_sub : sstar - g = a • s0 := by
      simp [sstar]
    have hpair : sstar h = g h + a * s0 h := by
      simp [sstar, smul_eq_mul]
    have hpair' : sstar h = g h + a * ‖h‖ := by
      simpa [hs0_pair] using hpair
    have hnorm_le : Module.Dual.unitSphereSup (sstar - g) ≤ a := by
      have hle1 : Module.Dual.unitSphereSup (a • s0) ≤ a * Module.Dual.unitSphereSup s0 :=
        unitSphereSup_smul_le_of_nonneg (a := a) ha_nonneg (s := s0)
      have hle2 : a * Module.Dual.unitSphereSup s0 ≤ a := by
        have hle2' := mul_le_mul_of_nonneg_left hs0_le ha_nonneg
        simpa using hle2'
      simpa [hsstar_sub] using (hle1.trans hle2)
    have hpow : (Module.Dual.unitSphereSup (sstar - g)) ^ (2 : ℕ) ≤ a ^ (2 : ℕ) := by
      have hnonneg : 0 ≤ Module.Dual.unitSphereSup (sstar - g) :=
        unitSphereSup_nonneg (sstar - g)
      have hmul : Module.Dual.unitSphereSup (sstar - g) * Module.Dual.unitSphereSup (sstar - g) ≤ a * a :=
        mul_self_le_mul_self hnonneg hnorm_le
      simpa [pow_two] using hmul
    have hnonpos : -(1 / (2 * L)) ≤ 0 := by
      have hpos : 0 < (1 / (2 * L)) := by
        have : 0 < 2 * L := by linarith
        exact one_div_pos.mpr this
      linarith
    have hneg_le : -(1 / (2 * L)) * a ^ (2 : ℕ) ≤
        -(1 / (2 * L)) * (Module.Dual.unitSphereSup (sstar - g)) ^ (2 : ℕ) := by
      exact mul_le_mul_of_nonpos_left hpow hnonpos
    have haux : (1 / 2 : ℝ) * L * ‖h‖ ^ (2 : ℕ) =
        a * ‖h‖ - (1 / (2 * L)) * a ^ (2 : ℕ) := by
      have hL' : L ≠ 0 := by linarith
      field_simp [a, hL']
      ring
    have hineq : (1 / 2 : ℝ) * L * ‖h‖ ^ (2 : ℕ) ≤
        a * ‖h‖ - (1 / (2 * L)) * (Module.Dual.unitSphereSup (sstar - g)) ^ (2 : ℕ) := by
      nlinarith [haux, hneg_le]
    calc
      g h + (1 / 2 : ℝ) * L * ‖h‖ ^ (2 : ℕ)
          ≤ g h +
              (a * ‖h‖ - (1 / (2 * L)) * (Module.Dual.unitSphereSup (sstar - g)) ^ (2 : ℕ)) := by
                simpa [add_comm, add_left_comm, add_assoc] using
                  (add_le_add_left hineq (g h))
      _ = sstar h - (1 / (2 * L)) * (Module.Dual.unitSphereSup (sstar - g)) ^ (2 : ℕ) := by
            simp [hpair', sub_eq_add_neg, add_assoc]

/-- For positive `L`, the shifted quadratic dual payoff has an attained maximum equal to
`g h + (1 / 2) * L * ‖h‖²` on a finite-dimensional real normed space. -/
theorem quadraticPayoff_isGreatest {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (g : Module.Dual ℝ E) (h : E) (L : ℝ)
    (hL : 0 < L) :
    IsGreatest
      ((fun s : Module.Dual ℝ E =>
          s h - (1 / (2 * L)) * unitSphereSup (s - g) ^ (2 : ℕ)) '' Set.univ)
      (g h + (1 / 2 : ℝ) * L * ‖h‖ ^ (2 : ℕ)) := by
  obtain ⟨s, hs⟩ := exists_quadraticPayoff_ge g h L hL
  refine ⟨⟨s, Set.mem_univ _, le_antisymm (quadraticPayoff_le g h L hL s) hs⟩, ?_⟩
  rintro _ ⟨s', -, rfl⟩
  exact quadraticPayoff_le g h L hL s'

/-- For positive `L`, the supremum of the shifted quadratic dual payoff is
`g h + (1 / 2) * L * ‖h‖²`. -/
theorem quadraticPayoff_sSup {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (g : Module.Dual ℝ E) (h : E) (L : ℝ)
    (hL : 0 < L) :
    g h + (1 / 2 : ℝ) * L * ‖h‖ ^ (2 : ℕ) =
      sSup
        ((fun s : Module.Dual ℝ E =>
            s h -
              (1 / (2 * L)) * (unitSphereSup (s - g)) ^ (2 : ℕ)) ''
          (Set.univ : Set (Module.Dual ℝ E))) := by
  exact (quadraticPayoff_isGreatest g h L hL).csSup_eq.symm

end Module.Dual
