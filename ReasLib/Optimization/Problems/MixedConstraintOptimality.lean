/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Problems.StandardConstraintProblem
public import ReasLib.Optimization.Problems.IndexedConstraintProblem.LagrangianHessian
public import ReasLib.Optimization.Problems.IndexedConstraintProblem.LinearizedFeasibility
public import ReasLib.Analysis.InnerProductSpace.EuclideanSpace
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.Linarith

/-!
# Optimality conditions for mixed constraints

The Euclidean mixed-constraint formulation inherits its Lagrangian, linearized
feasible directions, and Karush–Kuhn–Tucker conditions from the indexed problem.
The module packages a second-order sufficient condition using pointwise `C²`
data and positivity of the Lagrangian Hessian on every nonzero linearized
feasible direction. It also bounds the multiplier-weighted constraint sum below
by the negative product of the multiplier ℓ∞ norm and the violation ℓ₁ norm.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 10.6.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Gradient

namespace ReasLib.Optimization.Constraints.MixedConstraintProblem

variable {n m : ℕ}

/-- Express a mixed Euclidean problem in raw coordinates with its original equality and
inequality blocks. -/
def toIndexedProblem (problem : MixedConstraintProblem n m) :
    IndexedConstraintProblem (Fin m) (Fin n → ℝ)
      (StandardConstrainedOptimizationProblem.equivMixedConstraintProblem.symm problem).eqIndices
      (StandardConstrainedOptimizationProblem.equivMixedConstraintProblem.symm problem).ineqIndices :=
  (StandardConstrainedOptimizationProblem.equivMixedConstraintProblem.symm problem).toIndexedProblem

/-- The Lagrangian of a mixed problem evaluated at a Euclidean point and multiplier vector. -/
abbrev lagrangian (problem : MixedConstraintProblem n m)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  problem.toIndexedProblem.lagrangian x.ofLp lam.ofLp

/-- The mixed Lagrangian subtracts the full multiplier-weighted constraint sum from the
objective. -/
theorem lagrangian_eq (problem : MixedConstraintProblem n m)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    problem.lagrangian x lam =
      problem.objective x - ∑ i : Fin m, lam i * problem.constraint i x := by
  rw [lagrangian, IndexedConstraintProblem.lagrangian_apply]
  rfl

/-- The directional constraint pairing in Euclidean coordinates is the pullback of the indexed
constraint derivative pairing. -/
abbrev linearizedConstraintPairing (problem : MixedConstraintProblem n m)
    (xStar d : EuclideanSpace ℝ (Fin n)) (i : Fin m) : ℝ :=
  problem.toIndexedProblem.linearizedConstraintPairing xStar.ofLp d.ofLp i

/-- The constraint pairing evaluates the Fréchet derivative of the original Euclidean constraint
on the direction. -/
theorem linearizedConstraintPairing_eq_fderiv (problem : MixedConstraintProblem n m)
    (xStar d : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    problem.linearizedConstraintPairing xStar d i =
      fderiv ℝ (problem.constraint i) xStar d := by
  have hconstraint : problem.toIndexedProblem.euclideanConstraint i = problem.constraint i := by
    rw [IndexedConstraintProblem.euclideanConstraint_eq]
    funext x
    change problem.constraint i (WithLp.toLp 2 x.ofLp) = problem.constraint i x
    rw [WithLp.toLp_ofLp]
  simpa only [hconstraint, WithLp.toLp_ofLp] using
    problem.toIndexedProblem.linearizedConstraintPairing_eq_euclideanConstraint xStar.ofLp d.ofLp i

/-- The Euclidean directions whose coordinate vectors are linearized feasible directions at the
coordinate vector of the base point. -/
def linearizedFeasibleDirectionSet (problem : MixedConstraintProblem n m)
    (xStar : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {d | d.ofLp ∈ problem.toIndexedProblem.linearizedFeasibleDirectionSet xStar.ofLp}

/-- Linearized feasibility requires a feasible base point, differentiability of the active
constraints, zero equality pairings and nonnegative tight inequality pairings. -/
theorem mem_linearizedFeasibleDirectionSet_iff (problem : MixedConstraintProblem n m)
    (xStar d : EuclideanSpace ℝ (Fin n)) :
    d ∈ problem.linearizedFeasibleDirectionSet xStar ↔
      xStar ∈ problem.feasibleSet ∧
        problem.toIndexedProblem.HasDifferentiableActiveConstraintsAt xStar.ofLp ∧
        (∀ i : Fin m, i.1 < problem.eqCount →
          problem.linearizedConstraintPairing xStar d i = 0) ∧
        ∀ i : Fin m, problem.eqCount ≤ i.1 → problem.constraint i xStar = 0 →
          0 ≤ problem.linearizedConstraintPairing xStar d i := by
  change d.ofLp ∈ problem.toIndexedProblem.linearizedFeasibleDirectionSet xStar.ofLp ↔ _
  have hfeasible : xStar.ofLp ∈ problem.toIndexedProblem.toMinimizationProblem.feasibleSet ↔
      xStar ∈ problem.feasibleSet := problem.mem_coordinateFeasibleSet_iff xStar
  rw [problem.toIndexedProblem.mem_linearizedFeasibleDirectionSet_iff_explicit, hfeasible]
  simp only [IndexedConstraintProblem.mem_activeInequalityIndices_iff, and_imp]
  rfl

/-- A mixed-problem Lagrange multiplier satisfies the Euclidean KKT conditions and has a
Lagrangian differentiable at the base point. -/
structure IsLagrangeMultiplier (problem : MixedConstraintProblem n m)
    (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : EuclideanSpace ℝ (Fin m)) : Prop where
  toIsEuclideanKKTPoint : problem.toIndexedProblem.IsEuclideanKKTPoint xStar lamStar.ofLp
  lagrangianDifferentiableAt :
    DifferentiableAt ℝ (fun x ↦ problem.lagrangian x lamStar) xStar

/-- Multiplier evidence is equivalent to primal feasibility, nonnegative inequality multipliers,
Lagrangian differentiability and stationarity, and complementary slackness. -/
theorem isLagrangeMultiplier_iff (problem : MixedConstraintProblem n m)
    (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : EuclideanSpace ℝ (Fin m)) :
    problem.IsLagrangeMultiplier xStar lamStar ↔
      xStar ∈ problem.feasibleSet ∧
        (∀ i : Fin m, problem.eqCount ≤ i.1 → 0 ≤ lamStar i) ∧
        DifferentiableAt ℝ (fun x ↦ problem.lagrangian x lamStar) xStar ∧
        ∇ (fun x ↦ problem.lagrangian x lamStar) xStar = 0 ∧
        ∀ i : Fin m, problem.eqCount ≤ i.1 → lamStar i * problem.constraint i xStar = 0 := by
  have hfeasible : xStar.ofLp ∈ problem.toIndexedProblem.toMinimizationProblem.feasibleSet ↔
      xStar ∈ problem.feasibleSet := problem.mem_coordinateFeasibleSet_iff xStar
  have hkkt :
      problem.toIndexedProblem.IsEuclideanKKTPoint xStar lamStar.ofLp ↔
        xStar ∈ problem.feasibleSet ∧
          (∀ i : Fin m, problem.eqCount ≤ i.1 → 0 ≤ lamStar i) ∧
          ∇ (fun x ↦ problem.lagrangian x lamStar) xStar = 0 ∧
          ∀ i : Fin m, problem.eqCount ≤ i.1 → lamStar i * problem.constraint i xStar = 0 := by
    rw [problem.toIndexedProblem.isEuclideanKKTPoint_iff, hfeasible,
      IndexedConstraintProblem.euclideanLagrangian_eq]
    rfl
  constructor
  · intro h
    obtain ⟨hf, hd, hs, hc⟩ := hkkt.mp h.toIsEuclideanKKTPoint
    exact ⟨hf, hd, h.lagrangianDifferentiableAt, hs, hc⟩
  · rintro ⟨hf, hd, hdiff, hs, hc⟩
    exact ⟨hkkt.mpr ⟨hf, hd, hs, hc⟩, hdiff⟩

variable {problem : MixedConstraintProblem n m}
  {xStar : EuclideanSpace ℝ (Fin n)} {lamStar : EuclideanSpace ℝ (Fin m)}

/-- A multiplier point lies in the Euclidean feasible set. -/
theorem IsLagrangeMultiplier.feasible (h : problem.IsLagrangeMultiplier xStar lamStar) :
    xStar ∈ problem.feasibleSet :=
  (problem.isLagrangeMultiplier_iff xStar lamStar).mp h |>.1

/-- Every inequality multiplier is nonnegative. -/
theorem IsLagrangeMultiplier.dualFeasible (h : problem.IsLagrangeMultiplier xStar lamStar) :
    ∀ i : Fin m, problem.eqCount ≤ i.1 → 0 ≤ lamStar i :=
  (problem.isLagrangeMultiplier_iff xStar lamStar).mp h |>.2.1

/-- The Euclidean Lagrangian gradient vanishes at the multiplier point. -/
theorem IsLagrangeMultiplier.stationarity (h : problem.IsLagrangeMultiplier xStar lamStar) :
    ∇ (fun x ↦ problem.lagrangian x lamStar) xStar = 0 :=
  (problem.isLagrangeMultiplier_iff xStar lamStar).mp h |>.2.2.2.1

/-- Each inequality multiplier times its constraint value vanishes at the multiplier point. -/
theorem IsLagrangeMultiplier.complementarySlackness
    (h : problem.IsLagrangeMultiplier xStar lamStar) :
    ∀ i : Fin m, problem.eqCount ≤ i.1 → lamStar i * problem.constraint i xStar = 0 :=
  (problem.isLagrangeMultiplier_iff xStar lamStar).mp h |>.2.2.2.2

/-- The Lagrangian Hessian quadratic form evaluated on a Euclidean direction through the
indexed problem. -/
abbrev lagrangianHessianQuadratic (problem : MixedConstraintProblem n m)
    (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : EuclideanSpace ℝ (Fin m))
    (d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  problem.toIndexedProblem.lagrangianHessianQuadratic xStar.ofLp lamStar.ofLp d.ofLp

/-- At a multiplier point where the objective and all constraints are `C²`, the Lagrangian
Hessian is positive on every nonzero linearized feasible direction. -/
structure SecondOrderSufficientCondition (problem : MixedConstraintProblem n m)
    (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : EuclideanSpace ℝ (Fin m)) : Prop where
  isLagrangeMultiplier : problem.IsLagrangeMultiplier xStar lamStar
  objective_contDiffAt : ContDiffAt ℝ 2 problem.objective xStar
  constraint_contDiffAt : ∀ i, ContDiffAt ℝ 2 (problem.constraint i) xStar
  lagrangianHessianQuadratic_pos :
    ∀ d ∈ problem.linearizedFeasibleDirectionSet xStar,
      d ≠ 0 → 0 < problem.lagrangianHessianQuadratic xStar lamStar d

/-- The second-order sufficient condition is equivalent to multiplier evidence, pointwise
`C²` objective and constraints, and strict Hessian positivity on nonzero linearized feasible
directions. -/
theorem secondOrderSufficientCondition_iff (problem : MixedConstraintProblem n m)
    (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : EuclideanSpace ℝ (Fin m)) :
    problem.SecondOrderSufficientCondition xStar lamStar ↔
      problem.IsLagrangeMultiplier xStar lamStar ∧
        ContDiffAt ℝ 2 problem.objective xStar ∧
        (∀ i, ContDiffAt ℝ 2 (problem.constraint i) xStar) ∧
        ∀ d ∈ problem.linearizedFeasibleDirectionSet xStar,
          d ≠ 0 → 0 < problem.lagrangianHessianQuadratic xStar lamStar d :=
  ⟨fun h ↦ ⟨h.isLagrangeMultiplier, h.objective_contDiffAt, h.constraint_contDiffAt,
    h.lagrangianHessianQuadratic_pos⟩, fun ⟨hm, hf, hc, hp⟩ ↦ ⟨hm, hf, hc, hp⟩⟩

/-- The multiplier-weighted constraint sum vanishes at a multiplier point by feasibility
and complementary slackness. -/
theorem IsLagrangeMultiplier.sum_mul_constraint_eq_zero
    (h : problem.IsLagrangeMultiplier xStar lamStar) :
    ∑ i : Fin m, lamStar i * problem.constraint i xStar = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i.1 < problem.eqCount
  · rw [(problem.mem_feasibleSet_iff xStar).mp h.feasible |>.1 i hi, mul_zero]
  · exact h.complementarySlackness i (Nat.le_of_not_lt hi)

/-- The Lagrangian agrees with the objective at a multiplier point. -/
theorem IsLagrangeMultiplier.lagrangian_eq_objective
    (h : problem.IsLagrangeMultiplier xStar lamStar) :
    problem.lagrangian xStar lamStar = problem.objective xStar := by
  rw [problem.lagrangian_eq, h.sum_mul_constraint_eq_zero, sub_zero]

/-- Pointwise differentiability of order `k` for the objective and every constraint passes
to the raw-coordinate problem. -/
theorem contDiffAt_coordinateData (problem : MixedConstraintProblem n m)
    (xStar : EuclideanSpace ℝ (Fin n)) {k : WithTop ℕ∞}
    (h_obj : ContDiffAt ℝ k problem.objective xStar)
    (h_constr : ∀ i, ContDiffAt ℝ k (problem.constraint i) xStar) :
    ContDiffAt ℝ k problem.toIndexedProblem.objective xStar.ofLp ∧
      ∀ i, ContDiffAt ℝ k (problem.toIndexedProblem.constraint i) xStar.ofLp := by
  have h_toLp : ContDiffAt ℝ k
      (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) xStar.ofLp :=
    PiLp.contDiff_toLp.contDiffAt
  constructor
  · change ContDiffAt ℝ k (problem.objective ∘ WithLp.toLp 2) xStar.ofLp
    simpa only [WithLp.toLp_ofLp] using h_obj.comp xStar.ofLp h_toLp
  · intro i
    change ContDiffAt ℝ k (problem.constraint i ∘ WithLp.toLp 2) xStar.ofLp
    simpa only [WithLp.toLp_ofLp] using (h_constr i).comp xStar.ofLp h_toLp

/-- Indexed Euclidean KKT evidence and pointwise `C²` objective and constraint data
give a mixed-problem multiplier with a differentiable Lagrangian at the base point. -/
def IsLagrangeMultiplier.ofKKTOfContDiffAt
    (hkkt : problem.toIndexedProblem.IsEuclideanKKTPoint xStar lamStar.ofLp)
    (h_obj : ContDiffAt ℝ 2 problem.objective xStar)
    (h_constr : ∀ i, ContDiffAt ℝ 2 (problem.constraint i) xStar) :
    problem.IsLagrangeMultiplier xStar lamStar := by
  obtain ⟨h_obj_coord, h_constr_coord⟩ :=
    problem.contDiffAt_coordinateData xStar h_obj h_constr
  have h_lagrangian := problem.toIndexedProblem.contDiffAt_euclideanLagrangian
    xStar.ofLp lamStar.ofLp h_obj_coord h_constr_coord
  rw [WithLp.toLp_ofLp] at h_lagrangian
  change ContDiffAt ℝ 2 (fun x ↦ problem.lagrangian x lamStar) xStar at h_lagrangian
  exact ⟨hkkt, h_lagrangian.differentiableAt (by norm_num)⟩

/-- Indexed Euclidean KKT evidence, pointwise `C²` data and strict Lagrangian Hessian
positivity on nonzero linearized feasible directions give the mixed second-order
sufficient condition. -/
def SecondOrderSufficientCondition.ofKKT
    (hkkt : problem.toIndexedProblem.IsEuclideanKKTPoint xStar lamStar.ofLp)
    (h_obj : ContDiffAt ℝ 2 problem.objective xStar)
    (h_constr : ∀ i, ContDiffAt ℝ 2 (problem.constraint i) xStar)
    (h_pos : ∀ d ∈ problem.linearizedFeasibleDirectionSet xStar,
      d ≠ 0 → 0 < problem.lagrangianHessianQuadratic xStar lamStar d) :
    problem.SecondOrderSufficientCondition xStar lamStar :=
  ⟨IsLagrangeMultiplier.ofKKTOfContDiffAt hkkt h_obj h_constr, h_obj, h_constr, h_pos⟩

/-- For multipliers nonnegative on the inequality block, the full multiplier-weighted
constraint sum is bounded below by minus the product of the multiplier ℓ∞ norm and the
signed violation ℓ₁ norm. -/
theorem neg_lInfNorm_mul_violation_le_sum
    (problem : MixedConstraintProblem n m) (x : EuclideanSpace ℝ (Fin n)) (lamStar : EuclideanSpace ℝ (Fin m))
    (h_dual : ∀ i : Fin m, problem.eqCount ≤ i.1 → 0 ≤ lamStar i) :
    -EuclideanSpace.lInfNorm lamStar * EuclideanSpace.l1Norm (problem.constraintViolation x) ≤ ∑ i : Fin m, lamStar i * problem.constraint i x := by
  have hcoord_bound :
      ∀ i : Fin m, |lamStar i| ≤ EuclideanSpace.lInfNorm lamStar := by
    intro i
    rw [linftyNorm_eq_coordNorm]
    exact norm_le_pi_norm (EuclideanSpace.equiv (Fin m) ℝ lamStar) i
  have hcoord :
      ∀ i : Fin m,
        -EuclideanSpace.lInfNorm lamStar * |(problem.constraintViolation x) i| ≤ lamStar i * problem.constraint i x := by
    intro i
    by_cases hi : i.1 < problem.eqCount
    · have hlam_left : -EuclideanSpace.lInfNorm lamStar ≤ lamStar i := (abs_le.mp (hcoord_bound i)).1
      have hlam_right : lamStar i ≤ EuclideanSpace.lInfNorm lamStar := (abs_le.mp (hcoord_bound i)).2
      have hviolation :
          (problem.constraintViolation x) i = problem.constraint i x := by
        simp [problem.constraintViolation_eq, PiLp.toLp_apply, hi]
      by_cases hci : 0 ≤ problem.constraint i x
      · rw [hviolation, abs_of_nonneg hci]
        nlinarith
      · have hci' : problem.constraint i x ≤ 0 := le_of_not_ge hci
        rw [hviolation, abs_of_nonpos hci']
        nlinarith
    · have hi_ineq : problem.eqCount ≤ i.1 := Nat.le_of_not_lt hi
      have hlam_nonneg : 0 ≤ lamStar i := h_dual i hi_ineq
      have hlam_right : lamStar i ≤ EuclideanSpace.lInfNorm lamStar := by
        exact (abs_le.mp (hcoord_bound i)).2
      have hviolation :
          (problem.constraintViolation x) i = min (problem.constraint i x) 0 := by
        simp [problem.constraintViolation_eq, PiLp.toLp_apply, hi]
      by_cases hci : problem.constraint i x ≤ 0
      · rw [hviolation, min_eq_left hci, abs_of_nonpos hci]
        nlinarith
      · have hci_nonneg : 0 ≤ problem.constraint i x := le_of_not_ge hci
        rw [hviolation, min_eq_right hci_nonneg, abs_zero]
        nlinarith
  -- Sum the coordinatewise bounds and rewrite the `ℓ₁` norm as a finite sum of absolute values.
  calc
    -EuclideanSpace.lInfNorm lamStar * EuclideanSpace.l1Norm (problem.constraintViolation x) =
        ∑ i : Fin m, -EuclideanSpace.lInfNorm lamStar * |(problem.constraintViolation x) i| := by
          rw [EuclideanSpace.l1Norm_eq_sum_abs, Finset.mul_sum]
    _ ≤ ∑ i : Fin m, lamStar i * problem.constraint i x := by
      exact Finset.sum_le_sum fun i _ ↦ hcoord i

end ReasLib.Optimization.Constraints.MixedConstraintProblem
