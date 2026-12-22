/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zhiyan Wang, Yijie Wang, Yunxi Duan, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.QuadraticForm
import ReasLib.Data.EReal.RealBounds
import ReasLib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Basis.VectorSpace
public import ReasLib.Analysis.Convex.Conjugate
public import ReasLib.Analysis.Convex.Conjugate.Coordinate
import ReasLib.LinearAlgebra.Matrix.DotProduct
public import ReasLib.Analysis.Normed.Dual
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ReasLib.Algebra.Order.Ring.Quadratic
import Mathlib.Tactic.FieldSimp
public import ReasLib.Analysis.Convex.FunctionClosure
public import ReasLib.Analysis.Convex.ProperFunctionOn
public import Mathlib.LinearAlgebra.Matrix.PosDef
import ReasLib.Analysis.Convex.QuadraticAffine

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

/-- The quadratic function on finite real coordinate space given by half the
self-dot product, viewed as an extended-real value. -/
def quadraticHalfInner (n : ℕ) : (Fin n → ℝ) → EReal :=
  fun x => (((1 / 2 : ℝ) * (x ⬝ᵥ x) : ℝ) : EReal)

/-- The coordinate quadratic evaluates to half the self-dot product at every vector. -/
theorem quadraticHalfInner_apply (n : ℕ) (x : Fin n → ℝ) :
    quadraticHalfInner n x = (((1 / 2 : ℝ) * (x ⬝ᵥ x) : ℝ) : EReal) := rfl

open scoped Matrix

namespace ERealConvex

/-- For real coordinate vectors `x` and `xStar`, the quadratic Fenchel objective
`⟪x, xStar⟫ - (1/2)⟪x,x⟫` is bounded by `(1/2)⟪xStar,xStar⟫`. -/
lemma quadraticHalfInner_objective_le (n : Nat) (x xStar : Fin n → Real) :
    ((x ⬝ᵥ xStar : Real) : EReal) - quadraticHalfInner n x ≤ quadraticHalfInner n xStar := by
  classical
  -- First prove the real inequality `⟪x,x*⟫ ≤ (1/2)⟪x,x⟫ + (1/2)⟪x*,x*⟫` by summing
  -- `2ab ≤ a^2 + b^2` componentwise.
  have h2 :
      2 * (x ⬝ᵥ xStar : Real) ≤ (x ⬝ᵥ x) + (xStar ⬝ᵥ xStar) := by
    have hsum :
        (Finset.univ.sum fun i : Fin n => 2 * (x i * xStar i)) ≤
          Finset.univ.sum fun i : Fin n => x i * x i + xStar i * xStar i := by
      refine Finset.sum_le_sum ?_
      intro i _hi
      have : 0 ≤ (x i - xStar i) ^ 2 := sq_nonneg (x i - xStar i)
      nlinarith [this]
    -- Rewrite both sides back into dot products.
    -- Left: `∑ 2*(x_i*x*_i) = 2 * ∑ (x_i*x*_i)`.
    -- Right: `∑ (x_i^2 + (x*_i)^2) = ∑ x_i^2 + ∑ (x*_i)^2`.
    simpa [dotProduct, Finset.mul_sum, Finset.sum_add_distrib, mul_assoc, add_assoc, add_comm,
      add_left_comm] using hsum
  have hreal :
      (x ⬝ᵥ xStar : Real) - (1 / 2 : Real) * (x ⬝ᵥ x) ≤
        (1 / 2 : Real) * (xStar ⬝ᵥ xStar) := by
    linarith [h2]
  -- Cast the real inequality into `EReal` and normalize the expression.
  have hE :
      (((x ⬝ᵥ xStar : Real) - (1 / 2 : Real) * (x ⬝ᵥ x) : Real) : EReal) ≤
        (((1 / 2 : Real) * (xStar ⬝ᵥ xStar) : Real) : EReal) := by
    exact_mod_cast hreal
  -- Rewrite the goal into the coerced real inequality above.
  simpa [quadraticHalfInner, EReal.coe_sub, EReal.coe_mul, mul_assoc, mul_left_comm, mul_comm] using
    hE

end ERealConvex

/-- The Fenchel conjugate of `w(x) = (1/2)⟪x,x⟫` is itself. -/
lemma fenchelConjugate_quadraticHalfInner (n : Nat) :
    ERealConvex.fenchelConjugate (quadraticHalfInner n) = quadraticHalfInner n := by
  classical
  ext xStar
  unfold ERealConvex.fenchelConjugate
  refine le_antisymm ?_ ?_
  · -- Upper bound: every range term is bounded by `w(x*)`.
    refine sSup_le ?_
    rintro y ⟨x, rfl⟩
    exact ERealConvex.quadraticHalfInner_objective_le n x xStar
  · -- Lower bound: evaluate the supremum at the maximizer `x = x*`.
    have hle :
        ((xStar ⬝ᵥ xStar : Real) : EReal) - quadraticHalfInner n xStar ≤
          sSup
            (Set.range fun x : Fin n → Real =>
              ((x ⬝ᵥ xStar : Real) : EReal) - quadraticHalfInner n x) :=
      le_sSup ⟨xStar, rfl⟩
    have hterm :
        ((xStar ⬝ᵥ xStar : Real) : EReal) - quadraticHalfInner n xStar =
          quadraticHalfInner n xStar := by
      -- `⟪x*,x*⟫ - (1/2)⟪x*,x*⟫ = (1/2)⟪x*,x*⟫`.
      set a : Real := (xStar ⬝ᵥ xStar : Real)
      have ha : a - (1 / 2 : Real) * a = (1 / 2 : Real) * a := by ring
      calc
        ((xStar ⬝ᵥ xStar : Real) : EReal) - quadraticHalfInner n xStar
            = ((a : Real) : EReal) - (((1 / 2 : Real) * a : Real) : EReal) := by
                simp [quadraticHalfInner, a]
        _ = ((a - (1 / 2 : Real) * a : Real) : EReal) := by
              exact (EReal.coe_sub a ((1 / 2 : Real) * a)).symm
        _ = (((1 / 2 : Real) * a : Real) : EReal) := by
              exact_mod_cast ha
        _ = quadraticHalfInner n xStar := by simp [quadraticHalfInner, a]
    -- Conclude by rewriting with `hterm`.
    simpa [hterm] using hle

namespace ERealConvex

/-- The quadratic function `w(x) = (1/2)⟪x,x⟫` is convex on `ℝ^n`. -/
lemma convexFunction_quadraticHalfInner (n : Nat) : ConvexFunction (quadraticHalfInner n) := by
  classical
  -- Use the segment-inequality characterization on `Set.univ`.
  have hnotbot :
      ∀ x ∈ (Set.univ : Set (Fin n → Real)), quadraticHalfInner n x ≠ (⊥ : EReal) := by
    intro x _hx
    dsimp [quadraticHalfInner]
    exact EReal.coe_ne_bot _
  -- `ConvexFunction` is `ConvexFunctionOn Set.univ`.
  have hseg :=
    (convexFunctionOn_iff_segment_inequality (C := (Set.univ : Set (Fin n → Real)))
        (f := quadraticHalfInner n) (hC := (by simpa using (convex_univ : Convex ℝ (Set.univ))))
        hnotbot).2
  -- Provide the segment inequality.
  refine hseg (fun x _hx y _hy t ht0 ht1 => ?_)
  -- Reduce to a real inequality since `quadraticHalfInner` is finite everywhere.
  have ht0' : 0 < (t : Real) := ht0
  have ht1' : 0 < (1 - t : Real) := sub_pos.mpr ht1
  -- Real inequality: `w((1-t)x+ty) ≤ (1-t)w(x) + t w(y)`.
  have hreal :
      (1 / 2 : Real) *
            (((1 - t) • x + t • y) ⬝ᵥ ((1 - t) • x + t • y) : Real) ≤
          (1 - t) * ((1 / 2 : Real) * (x ⬝ᵥ x)) + t * ((1 / 2 : Real) * (y ⬝ᵥ y)) := by
    -- It suffices to show `z·z ≤ (1-t)(x·x) + t(y·y)`.
    have hreal' :
        (((1 - t) • x + t • y) ⬝ᵥ ((1 - t) • x + t • y) : Real) ≤
          (1 - t) * (x ⬝ᵥ x) + t * (y ⬝ᵥ y) := by
      -- Expand the left-hand side using bilinearity of `dotProduct`.
      -- Then `RHS - LHS = t(1-t) * ((x-y)·(x-y)) ≥ 0`.
      have hxmy_nonneg : 0 ≤ (x - y) ⬝ᵥ (x - y) := dotProduct_self_nonneg (v := x - y)
      have ht_nonneg : 0 ≤ t * (1 - t) := by nlinarith [ht0.le, ht1.le]
      have hdiff :
          (1 - t) * (x ⬝ᵥ x) + t * (y ⬝ᵥ y) -
              (((1 - t) • x + t • y) ⬝ᵥ ((1 - t) • x + t • y) : Real) =
            t * (1 - t) * ((x - y) ⬝ᵥ (x - y)) := by
        -- Normalize dot products and then `ring`.
        -- The simp step uses bilinearity plus `dotProduct_comm`.
        simp
          [sub_eq_add_neg, add_assoc, add_comm, add_left_comm, mul_assoc, mul_comm, mul_left_comm,
            dotProduct_add, dotProduct_smul, dotProduct_comm]
        ring
      have hge : 0 ≤
          (1 - t) * (x ⬝ᵥ x) + t * (y ⬝ᵥ y) -
              (((1 - t) • x + t • y) ⬝ᵥ ((1 - t) • x + t • y) : Real) := by
        -- Rewrite using `hdiff`.
        rw [hdiff]
        exact mul_nonneg ht_nonneg hxmy_nonneg
      linarith
    -- Reinsert the factor `1/2`.
    nlinarith [hreal']
  -- Cast the real inequality into `EReal` and simplify.
  have hE :
      (((1 / 2 : Real) *
              (((1 - t) • x + t • y) ⬝ᵥ ((1 - t) • x + t • y) : Real) : Real) : EReal) ≤
        (((1 - t) * ((1 / 2 : Real) * (x ⬝ᵥ x)) + t * ((1 / 2 : Real) * (y ⬝ᵥ y)) : Real) :
          EReal) := by
    exact_mod_cast hreal
  -- Match the statement expected by `convexFunctionOn_iff_segment_inequality`.
  simpa [quadraticHalfInner, EReal.coe_add, EReal.coe_mul, mul_add, add_mul, add_assoc, add_comm,
    add_left_comm, mul_assoc, mul_comm, mul_left_comm] using hE

/-- If `f* = f`, then `f` is pointwise bounded below by `w(x) = (1/2)⟪x,x⟫`. -/
private lemma quadraticHalfInner_le_of_fenchelConjugate_eq_self (n : Nat)
    (f : (Fin n → Real) → EReal) (hf : ERealConvex.fenchelConjugate f = f) :
    ∀ x : Fin n → Real, quadraticHalfInner n x ≤ f x := by
  classical
  intro x
  have hfix : ERealConvex.fenchelConjugate f x = f x := by
    simpa using congrArg (fun g => g x) hf
  -- Use the defining inequality `range term ≤ sSup` at `xStar = x` and `x = x`.
  have hx :
      ((x ⬝ᵥ x : Real) : EReal) - f x ≤ f x := by
    have hx' :
        ((x ⬝ᵥ x : Real) : EReal) - f x ≤ ERealConvex.fenchelConjugate f x := by
      unfold ERealConvex.fenchelConjugate
      exact le_sSup ⟨x, rfl⟩
    simpa [hfix] using hx'
  by_cases htop : f x = ⊤
  · simp [quadraticHalfInner, htop]
  by_cases hbot : f x = ⊥
  · -- `((x·x) : EReal) - ⊥ = ⊤`, contradicting `⊤ ≤ ⊥`.
    have : ¬ (((⊤ : EReal) ≤ (⊥ : EReal))) := by simp
    have hcontra : (⊤ : EReal) ≤ (⊥ : EReal) := by
      have hx' := hx
      simp [hbot] at hx'
    exact (this hcontra).elim
  -- Finite real value: convert to a real inequality.
  have hcoe : ((f x).toReal : EReal) = f x := EReal.coe_toReal htop hbot
  set r : Real := (f x).toReal
  have hfr : f x = (r : EReal) := by simpa [r] using hcoe.symm
  have hx' : ((x ⬝ᵥ x : Real) : EReal) - (r : EReal) ≤ (r : EReal) := by
    simpa [hfr] using hx
  have hx'' : (x ⬝ᵥ x : Real) - r ≤ r := by
    -- Rewrite the subtraction in `EReal` back to `Real`.
    have hxE : (((x ⬝ᵥ x : Real) : EReal) - (r : EReal)) ≤ (r : EReal) := hx'
    have hxE' := hxE
    rw [(EReal.coe_sub (x ⬝ᵥ x : Real) r).symm] at hxE'
    exact (EReal.coe_le_coe_iff).1 hxE'
  have hw : (1 / 2 : Real) * (x ⬝ᵥ x) ≤ r := by
    linarith [hx'']
  -- Cast back to `EReal` and rewrite `r` as `f x`.
  have hwE :
      (((1 / 2 : Real) * (x ⬝ᵥ x) : Real) : EReal) ≤ (r : EReal) := by
    exact_mod_cast hw
  simpa [quadraticHalfInner, hfr] using hwE

/-- Half the self-dot product is convex and is the unique convex fixed point
of Fenchel conjugation on finite real coordinate space. -/
theorem fenchelConjugate_fixedPoint_unique (n : Nat) :
    (ConvexFunction (quadraticHalfInner n) ∧
        ERealConvex.fenchelConjugate (quadraticHalfInner n) = quadraticHalfInner n) ∧
      ∀ f : (Fin n → Real) → EReal,
        ConvexFunction f → ERealConvex.fenchelConjugate f = f → f = quadraticHalfInner n := by
  refine ⟨?_, ?_⟩
  · exact ⟨convexFunction_quadraticHalfInner n, fenchelConjugate_quadraticHalfInner n⟩
  · intro f _hfConvex hfFix
    -- First show `w ≤ f` from the fixed-point identity.
    have hwle : ∀ x : Fin n → Real, quadraticHalfInner n x ≤ f x :=
      quadraticHalfInner_le_of_fenchelConjugate_eq_self n f hfFix
    -- Conjugation reverses order, so `f = f* ≤ w* = w`.
    have hanti := fenchelConjugate_antitone (n := n)
    have hfle : ∀ x : Fin n → Real, f x ≤ quadraticHalfInner n x := by
      intro x
      have := hanti (a := quadraticHalfInner n) (b := f) hwle x
      -- Rewrite using `f* = f` and `w* = w`.
      simpa [hfFix, fenchelConjugate_quadraticHalfInner n] using this
    -- Conclude by pointwise antisymmetry.
    funext x
    exact le_antisymm (hfle x) (hwle x)

end ERealConvex

open scoped Matrix

/-- If `P_L` acts as the identity on `L` and `Q ∘ Q' = P_L`, then `Q (Q' xStar) = xStar` on `L`. -/
private lemma comp_apply_eq_self_of_mem {n : Nat}
    (Q Q' P_L : (Fin n → Real) →ₗ[ℝ] (Fin n → Real)) (L : Submodule ℝ (Fin n → Real))
    (hQQ' : Q.comp Q' = P_L) (hP_L_id : ∀ xStar : Fin n → Real, xStar ∈ L → P_L xStar = xStar)
    {xStar : Fin n → Real} (hxStar : xStar ∈ L) : Q (Q' xStar) = xStar := by
  have hcomp : Q (Q' xStar) = P_L xStar := by
    simpa [LinearMap.comp_apply] using congrArg (fun T => T xStar) hQQ'
  simpa [hP_L_id xStar hxStar] using hcomp

/-- Completed-square inequality for the range term of the quadratic function
`x ↦ (1/2) * (x ⬝ᵥ Q x)` when `xStar ∈ L = range(Q)`. -/
private lemma quadraticHalfLinear_payoff_le_on_range {n : Nat}
    (Q Q' P_L : (Fin n → Real) →ₗ[ℝ] (Fin n → Real)) (L : Submodule ℝ (Fin n → Real))
    (hQQ' : Q.comp Q' = P_L) (hP_L_id : ∀ xStar : Fin n → Real, xStar ∈ L → P_L xStar = xStar)
    (hQsymm : ∀ x y : Fin n → Real, (Q x) ⬝ᵥ y = x ⬝ᵥ Q y)
    (hQpsd : ∀ x : Fin n → Real, 0 ≤ x ⬝ᵥ Q x) {xStar : Fin n → Real} (hxStar : xStar ∈ L) :
    ∀ x : Fin n → Real,
      ((x ⬝ᵥ xStar : Real) : EReal) - quadraticHalfLinear n Q x ≤ quadraticHalfLinear n Q' xStar := by
  classical
  intro x
  set q : Fin n → Real := Q' xStar
  have hQq : Q q = xStar := by
    simpa [q] using
      comp_apply_eq_self_of_mem (Q := Q) (Q' := Q') (P_L := P_L) (L := L) hQQ' hP_L_id hxStar
  have hpsd : 0 ≤ (x - q) ⬝ᵥ Q (x - q) := hQpsd (x - q)
  have hqx : (q ⬝ᵥ Q x : Real) = (x ⬝ᵥ Q q : Real) := by
    calc
      (q ⬝ᵥ Q x : Real) = (Q x ⬝ᵥ q : Real) := by simp [dotProduct_comm]
      _ = (x ⬝ᵥ Q q : Real) := by simpa using (hQsymm x q)
  have hEq :
      (x - q) ⬝ᵥ Q (x - q) =
        (x ⬝ᵥ Q x : Real) - 2 * (x ⬝ᵥ xStar : Real) + (xStar ⬝ᵥ q : Real) := by
    calc
      (x - q) ⬝ᵥ Q (x - q) =
          (x ⬝ᵥ Q x : Real) - (x ⬝ᵥ Q q : Real) - (q ⬝ᵥ Q x : Real) + (q ⬝ᵥ Q q : Real) := by
            simp [sub_eq_add_neg, add_dotProduct, dotProduct_add, map_add, map_neg, add_assoc,
              add_comm, add_left_comm]
      _ = (x ⬝ᵥ Q x : Real) - 2 * (x ⬝ᵥ Q q : Real) + (q ⬝ᵥ Q q : Real) := by
            nlinarith [hqx]
      _ = (x ⬝ᵥ Q x : Real) - 2 * (x ⬝ᵥ xStar : Real) + (xStar ⬝ᵥ q : Real) := by
            simp [hQq, dotProduct_comm]
  have hreal :
      (x ⬝ᵥ xStar : Real) - (1 / 2 : Real) * (x ⬝ᵥ Q x) ≤ (1 / 2 : Real) * (xStar ⬝ᵥ q) := by
    have h0 : 0 ≤ (x ⬝ᵥ Q x : Real) - 2 * (x ⬝ᵥ xStar : Real) + (xStar ⬝ᵥ q : Real) := by
      have h0' := hpsd
      rw [hEq] at h0'
      exact h0'
    have : 2 * (x ⬝ᵥ xStar : Real) ≤ (x ⬝ᵥ Q x : Real) + (xStar ⬝ᵥ q : Real) := by
      nlinarith
    linarith [h0]
  have hE :
      (((x ⬝ᵥ xStar : Real) - (1 / 2 : Real) * (x ⬝ᵥ Q x) : Real) : EReal) ≤
        (((1 / 2 : Real) * (xStar ⬝ᵥ q) : Real) : EReal) := by
    exact_mod_cast hreal
  simpa [quadraticHalfLinear, q, EReal.coe_sub, EReal.coe_mul, sub_eq_add_neg, mul_assoc, mul_comm,
    mul_left_comm, add_assoc, add_comm, add_left_comm] using hE

/-- For a dot-product symmetric positive semidefinite linear map `Q`, the Fenchel conjugate
of its half-quadratic equals the half-quadratic of `Q'` on `L = range Q` and is `⊤` off `L`.
The maps satisfy `Q ∘ Q' = Q' ∘ Q = P_L`, with `P_L` acting as the identity on `L`. -/
theorem fenchelConjugate_quadraticHalfLinear_pseudoinverse (n : Nat)
    (Q Q' P_L : (Fin n → Real) →ₗ[ℝ] (Fin n → Real)) (L : Submodule ℝ (Fin n → Real))
    (hL : L = LinearMap.range Q) (hQQ' : Q.comp Q' = P_L) (_hQ'Q : Q'.comp Q = P_L)
    (hP_L_id : ∀ xStar : Fin n → Real, xStar ∈ L → P_L xStar = xStar)
    (hQsymm : ∀ x y : Fin n → Real, (Q x) ⬝ᵥ y = x ⬝ᵥ Q y)
    (hQpsd : ∀ x : Fin n → Real, 0 ≤ x ⬝ᵥ Q x) :
    ERealConvex.fenchelConjugate (quadraticHalfLinear n Q) =
      (by
        classical
        exact fun xStar =>
          if xStar ∈ L then quadraticHalfLinear n Q' xStar else (⊤ : EReal)) := by
  classical
  ext xStar
  unfold ERealConvex.fenchelConjugate
  by_cases hxStar : xStar ∈ L
  · -- On `L`, complete the square to get the exact value.
    rw [ite_eq_left hxStar]
    refine le_antisymm ?_ ?_
    · -- Upper bound by the completed-square inequality.
      refine sSup_le ?_
      rintro y ⟨x, rfl⟩
      exact
        quadraticHalfLinear_payoff_le_on_range (Q := Q) (Q' := Q') (P_L := P_L) (L := L) hQQ'
          hP_L_id hQsymm hQpsd hxStar x
    · -- Lower bound: evaluate the supremum at `x = Q' xStar`.
      have hxQq : Q (Q' xStar) = xStar := by
        simpa using
          comp_apply_eq_self_of_mem (Q := Q) (Q' := Q') (P_L := P_L) (L := L) hQQ' hP_L_id hxStar
      have hle :
          (((Q' xStar ⬝ᵥ xStar : Real) : EReal) - quadraticHalfLinear n Q (Q' xStar)) ≤
            sSup
              (Set.range fun x : Fin n → Real =>
                ((x ⬝ᵥ xStar : Real) : EReal) - quadraticHalfLinear n Q x) :=
        le_sSup ⟨Q' xStar, rfl⟩
      have hterm :
          ((Q' xStar ⬝ᵥ xStar : Real) : EReal) - quadraticHalfLinear n Q (Q' xStar) =
            quadraticHalfLinear n Q' xStar := by
        -- `⟪Q' x*, x*⟫ - (1/2)⟪Q' x*, Q(Q' x*)⟫ = (1/2)⟪x*, Q' x*⟫`.
        set a : Real := (Q' xStar ⬝ᵥ xStar : Real)
        have ha : a - (1 / 2 : Real) * a = (1 / 2 : Real) * a := by ring
        calc
          ((Q' xStar ⬝ᵥ xStar : Real) : EReal) - quadraticHalfLinear n Q (Q' xStar) =
              ((a : Real) : EReal) -
                (((1 / 2 : Real) * (Q' xStar ⬝ᵥ Q (Q' xStar) : Real) : Real) : EReal) := by
                  simp [quadraticHalfLinear, a]
          _ = ((a : Real) : EReal) - (((1 / 2 : Real) * a : Real) : EReal) := by
                -- Use `Q (Q' xStar) = xStar`.
                simp [a, hxQq]
          _ = ((a - (1 / 2 : Real) * a : Real) : EReal) := by
                exact (EReal.coe_sub a ((1 / 2 : Real) * a)).symm
          _ = (((1 / 2 : Real) * a : Real) : EReal) := by
                exact_mod_cast ha
          _ = quadraticHalfLinear n Q' xStar := by
                simp [quadraticHalfLinear, a, dotProduct_comm]
      simpa [hterm] using hle
  · -- Off `L`, the range term is unbounded above.
    rw [ite_eq_right hxStar]
    -- Reduce to showing the supremum is `⊤` by real upper bounds.
    refine
      EReal.eq_of_forall_le_coe_iff (a := _) (b := (⊤ : EReal)) (fun μ => ?_)
    constructor
    · intro hle
      -- Construct a linear functional vanishing on `L` but sending `xStar` to `1`,
      -- then represent it as a dot product with a vector `v`.
      rcases
          LinearMap.exists_extend_of_notMem (p := L) (v := xStar) (f := (0 : L →ₗ[ℝ] Real))
            hxStar (1 : Real) with
        ⟨g, hgL, hgxStar⟩
      rcases linearMap_exists_dotProduct_representation (n := n) g with ⟨v, hv⟩
      have hxStar_v : xStar ⬝ᵥ v = 1 := by
        simpa [hv] using hgxStar
      have hQx_v : ∀ x : Fin n → Real, (Q x) ⬝ᵥ v = 0 := by
        intro x
        have hxmem : Q x ∈ L := by
          -- `Q x ∈ range Q = L`.
          rw [hL]
          exact ⟨x, rfl⟩
        have : g (Q x) = 0 := by
          have := congrArg (fun T : L →ₗ[ℝ] Real => T ⟨Q x, hxmem⟩) hgL
          simpa using this
        simpa [hv] using this
      have hQv : Q v = 0 := by
        -- From symmetry, `∀ x, x ⬝ᵥ Q v = 0`; take `x = Q v`.
        have hforall : ∀ x : Fin n → Real, x ⬝ᵥ Q v = 0 := by
          intro x
          have hx : (Q x) ⬝ᵥ v = x ⬝ᵥ Q v := by simpa using (hQsymm x v)
          simpa [hx] using hQx_v x
        have : (Q v) ⬝ᵥ (Q v) = 0 := by simpa using hforall (Q v)
        exact (dotProduct_self_eq_zero).1 this
      -- Evaluate the range term at `x = (μ + 1) • v`.
      set x : Fin n → Real := (μ + 1) • v
      have hx_term :
          ((x ⬝ᵥ xStar : Real) : EReal) - quadraticHalfLinear n Q x = ((μ + 1 : Real) : EReal) := by
        have hQx : Q x = 0 := by simp [x, hQv]
        have hdot : (x ⬝ᵥ xStar : Real) = μ + 1 := by
          have hdot1 : (x ⬝ᵥ xStar : Real) = (μ + 1) * (v ⬝ᵥ xStar : Real) := by
            simp [x, smul_dotProduct, smul_eq_mul]
          have hvx : (v ⬝ᵥ xStar : Real) = 1 := by
            simpa [dotProduct_comm] using hxStar_v
          simpa [hvx] using hdot1
        simp [quadraticHalfLinear, x, hdot, hQx, sub_eq_add_neg]
      have hx_le_sSup :
          ((μ + 1 : Real) : EReal) ≤
            sSup
              (Set.range fun x : Fin n → Real =>
                ((x ⬝ᵥ xStar : Real) : EReal) - quadraticHalfLinear n Q x) := by
        have hx_le :
            (((x ⬝ᵥ xStar : Real) : EReal) - quadraticHalfLinear n Q x) ≤
              sSup
                (Set.range fun z : Fin n → Real =>
                  ((z ⬝ᵥ xStar : Real) : EReal) - quadraticHalfLinear n Q z) :=
          le_sSup ⟨x, rfl⟩
        simpa [hx_term] using hx_le
      have hcontra : ((μ + 1 : Real) : EReal) ≤ (μ : EReal) := le_trans hx_le_sSup hle
      have : (μ + 1 : Real) ≤ μ := (EReal.coe_le_coe_iff).1 hcontra
      have : False := by linarith
      exact False.elim this
    · intro htop
      simp at htop

open scoped Matrix

/-- The quadratic form from a positive definite matrix is closed, convex, and proper. -/

lemma Matrix.quadraticHalf_closedConvex_and_proper {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQpos : Matrix.PosDef Q) :
    ERealFunction.ClosedConvexFunction (fun x ↦ (((1 / 2 : ℝ) * (x ⬝ᵥ (Q.mulVec x))) : EReal)) ∧
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ))
        (fun x ↦ (((1 / 2 : ℝ) * (x ⬝ᵥ (Q.mulVec x))) : EReal)) := by
  classical
  let g0 : (Fin n → ℝ) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x ⬝ᵥ (Q.mulVec x))
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ g0 (x : Fin n → ℝ)
  let gLin : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin n → ℝ) :=
    (WithLp.linearEquiv (p := (2 : ENNReal)) (K := ℝ) (V := Fin n → ℝ)).toLinearMap
  have hconv0 :
      ConvexOn ℝ (Set.univ : Set (Fin n → ℝ)) g0 := by
    simpa [g0] using
      (posSemidef_implies_convexity_quadratic (n := n) (Q := Q) (a := 0) (α := 0)
        (hpos := hQpos.posSemidef))
  have hconv :
      ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin n))) g := by
    have hconv' :=
      ConvexOn.comp_linearMap (s := (Set.univ : Set (Fin n → ℝ))) (f := g0) hconv0 gLin
    rw [Set.preimage_univ] at hconv'
    exact hconv'
  let gEReal : (Fin n → ℝ) → EReal :=
    fun x ↦ ((g (WithLp.toLp (p := (2 : ENNReal)) x) : ℝ) : EReal)
  have hproper : ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) gEReal :=
    ConvexOn.properConvexFunctionOn_coe_comp_toLp (f := g) hconv
  have hclosed : ERealFunction.ClosedConvexFunction gEReal :=
    ConvexOn.closedConvexFunction_coe_comp_toLp (f := g) hconv
  have hsimpa :
      gEReal = fun x ↦ (((1 / 2 : ℝ) * (x ⬝ᵥ (Q.mulVec x))) : EReal) := by
    funext x
    simp [gEReal, g, g0, EReal.coe_mul]
  rw [hsimpa] at hclosed hproper
  exact ⟨hclosed, hproper⟩

/-- The Fenchel conjugate of the quadratic form under positive definiteness. -/

lemma Matrix.fenchelConjugate_quadraticHalf {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQsymm : Q.IsSymm) (hQpos : Matrix.PosDef Q) :
    ERealConvex.fenchelConjugate (fun x ↦ (((1 / 2 : ℝ) * (x ⬝ᵥ (Q.mulVec x))) : EReal)) =
      fun xStar ↦ (((1 / 2 : ℝ) * (xStar ⬝ᵥ ((Q⁻¹).mulVec xStar))) : EReal) := by
  classical
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQpos.isUnit
  let Qlin : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.toLin' Q
  let QlinInv : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.toLin' (Q⁻¹)
  let L : Submodule ℝ (Fin n → ℝ) := LinearMap.range Qlin
  let P_L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) := LinearMap.id
  have hQQ' : Qlin.comp QlinInv = P_L := by
    simp [Qlin, QlinInv, P_L, (Matrix.toLin'_mul Q (Q⁻¹)).symm,
      Matrix.mul_nonsing_inv Q hdet, Matrix.toLin'_one]
  have hQ'Q : QlinInv.comp Qlin = P_L := by
    simp [Qlin, QlinInv, P_L, (Matrix.toLin'_mul (Q⁻¹) Q).symm,
      Matrix.nonsing_inv_mul Q hdet, Matrix.toLin'_one]
  have hP_L_id :
      ∀ xStar : Fin n → ℝ, xStar ∈ L → P_L xStar = xStar := by
    intro xStar hxStar
    simp [P_L]
  have hQsymm' : ∀ x y : Fin n → ℝ, (Qlin x) ⬝ᵥ y = x ⬝ᵥ Qlin y := by
    intro x y
    calc
      (Qlin x) ⬝ᵥ y = y ⬝ᵥ (Qlin x) := by simp [dotProduct_comm]
      _ = (Matrix.vecMul y Q) ⬝ᵥ x := by
        simp [Qlin, Matrix.dotProduct_mulVec]
      _ = (Q.transpose.mulVec y) ⬝ᵥ x := by
        simpa using congrArg (fun v ↦ v ⬝ᵥ x) (Matrix.mulVec_transpose Q y).symm
      _ = (Q.mulVec y) ⬝ᵥ x := by
        simp [Matrix.IsSymm.eq hQsymm]
      _ = x ⬝ᵥ Qlin y := by simp [Qlin, dotProduct_comm]
  have hQpsd : ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ Qlin x := by
    intro x
    by_cases hx : x = 0
    · simp [hx, Qlin]
    · have hpos : 0 < x ⬝ᵥ Qlin x := by
        simpa [Qlin] using hQpos.dotProduct_mulVec_pos hx
      exact le_of_lt hpos
  have hconj :=
    fenchelConjugate_quadraticHalfLinear_pseudoinverse (n := n) (Q := Qlin) (Q' := QlinInv)
      (P_L := P_L) (L := L) (hL := rfl) hQQ' hQ'Q hP_L_id hQsymm' hQpsd
  have hxStar_mem : ∀ xStar : Fin n → ℝ, xStar ∈ L := by
    intro xStar
    refine ⟨QlinInv xStar, ?_⟩
    have hcomp := congrArg (fun T ↦ T xStar) hQQ'
    dsimp [P_L, LinearMap.comp_apply] at hcomp
    exact hcomp
  have hconj' :
      ERealConvex.fenchelConjugate (quadraticHalfLinear n Qlin) =
        fun xStar ↦ quadraticHalfLinear n QlinInv xStar := by
    ext xStar
    have hxStar := hxStar_mem xStar
    simp [hconj, hxStar]
  have hQlin :
      quadraticHalfLinear n Qlin =
        fun x ↦ (((1 / 2 : ℝ) * (x ⬝ᵥ (Q.mulVec x))) : EReal) := by
    simpa using (Matrix.quadraticHalf_eq_quadraticHalfLinear (Q := Q)).symm
  have hQlinInv :
      quadraticHalfLinear n QlinInv =
        fun x ↦ (((1 / 2 : ℝ) * (x ⬝ᵥ ((Q⁻¹).mulVec x))) : EReal) := by
    simpa using (Matrix.quadraticHalf_eq_quadraticHalfLinear (Q := Q⁻¹)).symm
  simpa [hQlin, hQlinInv] using hconj'

/-- For a symmetric positive definite matrix `Q`, the half-quadratic
`x ↦ (1/2) * ⟪x, Q x⟫` is closed, proper and convex. Its Fenchel conjugate is the
half-quadratic of the inverse matrix. -/
theorem Matrix.quadraticHalf_closedProperConvex_and_conjugate {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQsymm : Q.IsSymm) (hQpos : Matrix.PosDef Q) :
    let f : (Fin n → ℝ) → EReal := fun x ↦ (((1 / 2 : ℝ) * (x ⬝ᵥ (Q.mulVec x))) : EReal)
    ERealFunction.ClosedConvexFunction f ∧
      ProperConvexFunctionOn (Set.univ : Set (Fin n → ℝ)) f ∧
        ERealConvex.fenchelConjugate f =
          fun xStar ↦ (((1 / 2 : ℝ) * (xStar ⬝ᵥ ((Q⁻¹).mulVec xStar))) : EReal) := by
  set f : (Fin n → ℝ) → EReal :=
    fun x ↦ (((1 / 2 : ℝ) * (x ⬝ᵥ (Q.mulVec x))) : EReal) with hf
  have hf_closed_proper := Matrix.quadraticHalf_closedConvex_and_proper (Q := Q) hQpos
  have hconj := Matrix.fenchelConjugate_quadraticHalf (Q := Q) hQsymm hQpos
  refine ⟨?_, ?_, ?_⟩
  · simpa [hf] using hf_closed_proper.1
  · simpa [hf] using hf_closed_proper.2
  · simpa [hf] using hconj
