/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Optimization.Problems.IndexedConstraintProblem.Lagrangian
public import ReasLib.Optimization.Problems.IndexedConstraintProblem.Euclidean
public import ReasLib.Optimization.Problems.IndexedConstraintProblem.DescentRegularity
import ReasLib.Analysis.Calculus.Gradient.Add
import ReasLib.Analysis.Calculus.Gradient.SMul
import ReasLib.Optimization.LineSearch.MixedConstraints
import Mathlib.Data.Finset.BooleanAlgebra

/-!
# Euclidean KKT conditions for indexed constraints

The Lagrangian subtracts the multiplier-weighted sum of the constraints from
the objective. The KKT conditions impose primal feasibility, nonnegativity and
complementary slackness for inequality multipliers, and a zero Euclidean
Lagrangian gradient. The module derives the corresponding weighted derivative
identity and proves existence of multipliers at differentiable feasible local
minimizers under descent regularity or the Abadie constraint qualification.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming* (2006), Chapter 8.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Gradient

namespace ReasLib.IndexedConstraintProblem

/-- The KKT conditions for a finite constraint family in real coordinates. Stationarity
uses the Euclidean gradient of the Lagrangian, with the minus sign appropriate to
nonnegative inequality constraints. -/
def IsEuclideanKKTPoint {ι : Type*} [Fintype ι] {n : ℕ} {E I : Set ι}
    (P : IndexedConstraintProblem ι (Fin n → ℝ) E I)
    (x : EuclideanSpace ℝ (Fin n)) (lam : ι → ℝ) : Prop :=
  x.ofLp ∈ P.toMinimizationProblem.feasibleSet ∧
    (∀ i ∈ I, 0 ≤ lam i) ∧
    gradient (fun z : EuclideanSpace ℝ (Fin n) ↦ P.lagrangian z.ofLp lam) x = 0 ∧
    ∀ i ∈ I, lam i * P.constraint i x.ofLp = 0

variable {ι : Type*} [Fintype ι] {n : ℕ} {E I : Set ι}

/-- The indexed Lagrangian transported from real coordinates to Euclidean space. -/
def euclideanLagrangian (problem : IndexedConstraintProblem ι (Fin n → ℝ) E I)
    (lam : ι → ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x ↦ problem.lagrangian ((EuclideanSpace.equiv (Fin n) ℝ) x) lam

/-- As a function, the Euclidean Lagrangian is obtained by composing the indexed
Lagrangian at fixed multipliers with the coordinate equivalence. -/
theorem euclideanLagrangian_eq (problem : IndexedConstraintProblem ι (Fin n → ℝ) E I)
    (lam : ι → ℝ) :
    problem.euclideanLagrangian lam =
      fun x : EuclideanSpace ℝ (Fin n) ↦ problem.lagrangian (EuclideanSpace.equiv (Fin n) ℝ x) lam :=
  rfl

/-- Evaluating the Euclidean Lagrangian uses the indexed Lagrangian at the corresponding
coordinate point. -/
@[simp] theorem euclideanLagrangian_apply (problem : IndexedConstraintProblem ι (Fin n → ℝ) E I)
    (lam : ι → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    problem.euclideanLagrangian lam x = problem.lagrangian (EuclideanSpace.equiv (Fin n) ℝ x) lam :=
  rfl

/-- The Euclidean Lagrangian subtracts the full multiplier-weighted sum of transported
constraints from the transported objective. -/
theorem euclideanLagrangian_eq_objective_sub_sum
    (problem : IndexedConstraintProblem ι (Fin n → ℝ) E I) (lam : ι → ℝ) :
    problem.euclideanLagrangian lam =
      fun x ↦ problem.euclideanObjective x - ∑ i : ι, lam i * problem.euclideanConstraint i x :=
  rfl

/-- Euclidean KKT evidence consists of primal feasibility, nonnegative inequality
multipliers, stationarity of the transported Lagrangian, and complementary slackness. -/
theorem isEuclideanKKTPoint_iff (problem : IndexedConstraintProblem ι (Fin n → ℝ) E I)
    (x : EuclideanSpace ℝ (Fin n)) (lam : ι → ℝ) :
    problem.IsEuclideanKKTPoint x lam ↔
      x.ofLp ∈ problem.toMinimizationProblem.feasibleSet ∧
        (∀ i ∈ I, 0 ≤ lam i) ∧
        ∇ (problem.euclideanLagrangian lam) x = 0 ∧
        ∀ i ∈ I, lam i * problem.constraint i x.ofLp = 0 :=
  Iff.rfl

/-- At a Euclidean KKT point, every equality constraint vanishes. -/
theorem IsEuclideanKKTPoint.eq_constraints {problem : IndexedConstraintProblem ι (Fin n → ℝ) E I}
    {x : EuclideanSpace ℝ (Fin n)} {lam : ι → ℝ} (h : problem.IsEuclideanKKTPoint x lam) :
    ∀ i ∈ E, problem.constraint i x.ofLp = 0 :=
  ((problem.mem_feasibleSet_iff x.ofLp).1 h.1).1

/-- At a Euclidean KKT point, every inequality constraint is nonnegative. -/
theorem IsEuclideanKKTPoint.ineq_constraints {problem : IndexedConstraintProblem ι (Fin n → ℝ) E I}
    {x : EuclideanSpace ℝ (Fin n)} {lam : ι → ℝ} (h : problem.IsEuclideanKKTPoint x lam) :
    ∀ i ∈ I, 0 ≤ problem.constraint i x.ofLp :=
  ((problem.mem_feasibleSet_iff x.ofLp).1 h.1).2

/-- At a Euclidean KKT point, an inequality multiplier vanishes if its index is outside
the set of active inequalities with strictly positive multipliers. -/
theorem IsEuclideanKKTPoint.multiplier_eq_zero_of_not_mem_positiveActive
    {P : IndexedConstraintProblem ι (Fin n → ℝ) E I}
    {x : EuclideanSpace ℝ (Fin n)} {lam : ι → ℝ} (h : P.IsEuclideanKKTPoint x lam)
    {i : ι} (hi : i ∈ I) (hnot : i ∉ P.positiveActiveInequalityIndices x.ofLp lam) :
    lam i = 0 := by
  have hkkt := (P.isEuclideanKKTPoint_iff x lam).1 h
  by_cases hactive : i ∈ P.activeInequalityIndices x.ofLp
  · have hnot_pos : ¬ 0 < lam i := fun hpos ↦
      hnot ((P.mem_positiveActiveInequalityIndices_iff x.ofLp lam i).2 ⟨hactive, hpos⟩)
    exact le_antisymm (not_lt.mp hnot_pos) (hkkt.2.1 i hi)
  · have hne : P.constraint i x.ofLp ≠ 0 := fun hz ↦
      hactive ((P.mem_activeInequalityIndices_iff x.ofLp i).2 ⟨hi, hz⟩)
    have hpos : 0 < P.constraint i x.ofLp :=
      lt_of_le_of_ne (h.ineq_constraints i hi) hne.symm
    exact (mul_eq_zero.mp (hkkt.2.2.2 i hi)).resolve_right hpos.ne'

omit [Fintype ι] in
/-- At a feasible point with differentiable constraints, absence of linearized descent
directions rules out Euclidean descent directions orthogonal to the equality gradients
and with nonnegative pairing against every active inequality gradient. -/
theorem euclideanDescentSystem_eq_empty_of_linearizedDescent_eq_empty
    (problem : IndexedConstraintProblem ι (Fin n → ℝ) E I) (xStar : Fin n → ℝ)
    (hxStar : xStar ∈ problem.toMinimizationProblem.feasibleSet)
    (h_constraints : problem.HasDifferentiableConstraintsAt xStar)
    (h_empty_linearized :
      problem.linearizedFeasibleDirectionSet xStar ∩
          ((WithLp.toLp 2) ⁻¹'
            descentDirections problem.euclideanObjective (WithLp.toLp 2 xStar)) =
        (∅ : Set (Fin n → ℝ))) :
    descentDirections problem.euclideanObjective (WithLp.toLp 2 xStar) ∩
        {u |
          (∀ i ∈ E,
            inner ℝ u (gradient (problem.euclideanConstraint i) (WithLp.toLp 2 xStar)) = 0) ∧
          ∀ i ∈ problem.activeInequalityIndices xStar,
            0 ≤ inner ℝ u (gradient (problem.euclideanConstraint i) (WithLp.toLp 2 xStar))} =
      (∅ : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro u hu
  let d : Fin n → ℝ := u.ofLp
  have hu_toLp : WithLp.toLp 2 d = u := rfl
  have hd_linearized : d ∈ problem.linearizedFeasibleDirectionSet xStar := by
    rw [problem.mem_linearizedFeasibleDirectionSet_iff_explicit]
    refine ⟨hxStar, h_constraints.hasDifferentiableActiveConstraintsAt, ?_, ?_⟩
    · intro i hi
      rw [problem.linearizedConstraintPairing_eq_inner_gradient xStar d i, hu_toLp]
      exact hu.2.1 i hi
    · intro i hi
      rw [problem.linearizedConstraintPairing_eq_inner_gradient xStar d i, hu_toLp]
      exact hu.2.2 i hi
  refine (Set.eq_empty_iff_forall_notMem.mp h_empty_linearized) d ⟨hd_linearized, ?_⟩
  change WithLp.toLp 2 d ∈ descentDirections problem.euclideanObjective (WithLp.toLp 2 xStar)
  rw [hu_toLp]
  exact hu.1

/-- At a point where the objective and all constraints are differentiable, the Euclidean
Lagrangian gradient is the objective gradient minus the multiplier-weighted constraint gradients. -/
theorem gradient_euclideanLagrangian
    (problem : IndexedConstraintProblem ι (Fin n → ℝ) E I)
    (xStar : Fin n → ℝ) (lam : ι → ℝ)
    (h_objective : DifferentiableAt ℝ problem.objective xStar)
    (h_constraints : problem.HasDifferentiableConstraintsAt xStar) :
    ∇ (problem.euclideanLagrangian lam) (WithLp.toLp 2 xStar) =
      gradient problem.euclideanObjective (WithLp.toLp 2 xStar) -
        ∑ i : ι, lam i • gradient (problem.euclideanConstraint i) (WithLp.toLp 2 xStar) := by
  have hf := ((problem.differentiableAt_euclideanObjective_iff xStar).2 h_objective).hasGradientAt
  have hc (i : ι) : HasGradientAt (fun x ↦ lam i * problem.euclideanConstraint i x)
      (lam i • gradient (problem.euclideanConstraint i) (WithLp.toLp 2 xStar))
      (WithLp.toLp 2 xStar) := by
    simpa using (((problem.differentiableAt_euclideanConstraint_iff i xStar).2
      (h_constraints i)).hasGradientAt.const_mul (lam i))
  rw [problem.euclideanLagrangian_eq_objective_sub_sum]
  exact (hf.sub (HasGradientAt.sum (u := Finset.univ) fun i _ ↦ hc i)).gradient

/-- At a Euclidean KKT point where the objective and all constraints are differentiable,
the objective derivative in any direction equals the multiplier-weighted sum of the
linearized constraint pairings in that direction. -/
theorem IsEuclideanKKTPoint.objective_fderiv_eq_sum
    {problem : IndexedConstraintProblem ι (Fin n → ℝ) E I} {xStar d : Fin n → ℝ}
    {lam : ι → ℝ} (h_kkt : problem.IsEuclideanKKTPoint (WithLp.toLp 2 xStar) lam)
    (h_objective : DifferentiableAt ℝ problem.objective xStar)
    (h_constraints : problem.HasDifferentiableConstraintsAt xStar) :
    fderiv ℝ problem.objective xStar d =
      ∑ i : ι, lam i * problem.linearizedConstraintPairing xStar d i := by
  have hstationary := (problem.isEuclideanKKTPoint_iff (WithLp.toLp 2 xStar) lam).1 h_kkt |>.2.2.1
  rw [problem.gradient_euclideanLagrangian xStar lam h_objective h_constraints,
    sub_eq_zero] at hstationary
  calc
    fderiv ℝ problem.objective xStar d =
        fderiv ℝ problem.euclideanObjective (WithLp.toLp 2 xStar) (WithLp.toLp 2 d) :=
      (problem.euclideanObjective_fderiv_eq xStar d).symm
    _ = inner ℝ (WithLp.toLp 2 d)
          (gradient problem.euclideanObjective (WithLp.toLp 2 xStar)) := by
      simpa using
        (inner_gradient_right (𝕜 := ℝ) (f := problem.euclideanObjective)
          (x := WithLp.toLp 2 d) (y := WithLp.toLp 2 xStar)).symm
    _ = ∑ i : ι, lam i * problem.linearizedConstraintPairing xStar d i := by
      rw [hstationary, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_right, problem.linearizedConstraintPairing_eq_inner_gradient xStar d i]

private theorem exists_isEuclideanKKTPoint_of_empty_euclideanDescentSystem
    (problem : IndexedConstraintProblem ι (Fin n → ℝ) E I) (xStar : Fin n → ℝ)
    (hxStar : xStar ∈ problem.toMinimizationProblem.feasibleSet)
    (h_objective : DifferentiableAt ℝ problem.objective xStar)
    (h_constraints : problem.HasDifferentiableConstraintsAt xStar)
    (h_empty :
      descentDirections problem.euclideanObjective (WithLp.toLp 2 xStar) ∩
          {u |
            (∀ i ∈ E,
              inner ℝ u (gradient (problem.euclideanConstraint i) (WithLp.toLp 2 xStar)) = 0) ∧
            ∀ i ∈ problem.activeInequalityIndices xStar,
              0 ≤ inner ℝ u (gradient (problem.euclideanConstraint i) (WithLp.toLp 2 xStar))} =
        (∅ : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ lamStar : ι → ℝ, problem.IsEuclideanKKTPoint (WithLp.toLp 2 xStar) lamStar := by
  classical
  let xStarE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 xStar
  let gradC (i : ι) := gradient (problem.euclideanConstraint i) xStarE
  have hf := ((problem.differentiableAt_euclideanObjective_iff xStar).2 h_objective).hasGradientAt
  have hdisj : Disjoint E (problem.activeInequalityIndices xStar) :=
    Set.disjoint_left.2 fun _ he ha ↦ Set.disjoint_left.1 problem.disjoint he ha.1
  obtain ⟨lam, hlam, hgrad⟩ :=
    (LineSearch.descentConstraints_eq_empty_iff_exists_multiplier E
      (problem.activeInequalityIndices xStar) hdisj problem.euclideanObjective xStarE
      (gradient problem.euclideanObjective xStarE) gradC hf).1 h_empty
  -- Keep the multipliers of equality constraints as well as tight inequalities.
  let active := Optimization.Constraints.activeConstraintIndices E I problem.constraint xStar
  let lamStar (i : ι) := if i ∈ active then lam i else 0
  have hsum (S : Set ι) :
      (@Finset.univ S (Fintype.ofFinite S)).sum (fun i ↦ lam i • gradC i) =
        ∑ i : ι, if i ∈ S then lam i • gradC i else 0 := by
    let indices : Finset S := @Finset.univ S (Fintype.ofFinite S)
    let emb : S ↪ ι := Function.Embedding.subtype (· ∈ S)
    calc
      indices.sum (fun i ↦ lam i • gradC i) =
          (indices.map emb).sum (fun i ↦ lam i • gradC i) :=
        (Finset.sum_map indices emb (fun i ↦ lam i • gradC i)).symm
      _ = (Finset.univ.filter (fun i : ι ↦ i ∈ S)).sum (fun i ↦ lam i • gradC i) := by
        rw [show indices.map emb = Finset.univ.filter (fun i : ι ↦ i ∈ S) from
          @Finset.univ_map_subtype ι _ (fun i ↦ i ∈ S) _ (Fintype.ofFinite S)]
      _ = ∑ i : ι, if i ∈ S then lam i • gradC i else 0 :=
        Finset.sum_filter (fun i : ι ↦ i ∈ S) (fun i ↦ lam i • gradC i)
  have hgradFull : gradient problem.euclideanObjective xStarE = ∑ i : ι, lamStar i • gradC i := by
    rw [hgrad, hsum E, hsum (problem.activeInequalityIndices xStar)]
    exact (problem.sum_active_multiplier_smul xStar lam gradC).symm
  have hmem (i : ι) : i ∈ active ↔ i ∈ E ∨ i ∈ problem.activeInequalityIndices xStar :=
    Iff.rfl
  have hinactive {i : ι} (hi : i ∈ I) (ha : i ∉ problem.activeInequalityIndices xStar) :
      i ∉ active :=
    fun hm ↦ (hmem i).1 hm |>.elim (fun he ↦ Set.disjoint_left.1 problem.disjoint he hi) ha
  refine ⟨lamStar, (problem.isEuclideanKKTPoint_iff xStarE lamStar).2 ⟨hxStar, ?_, ?_, ?_⟩⟩
  · intro i hi
    by_cases ha : i ∈ problem.activeInequalityIndices xStar
    · simpa [lamStar, (hmem i).2 (Or.inr ha)] using hlam i ha
    · simp [lamStar, hinactive hi ha]
  · change ∇ (problem.euclideanLagrangian lamStar) (WithLp.toLp 2 xStar) = 0
    rw [problem.gradient_euclideanLagrangian xStar lamStar h_objective h_constraints]
    exact sub_eq_zero.mpr hgradFull
  · intro i hi
    change lamStar i * problem.constraint i xStar = 0
    by_cases ha : i ∈ problem.activeInequalityIndices xStar
    · rw [ha.2, mul_zero]
    · simp [lamStar, hinactive hi ha]

/-- A feasible local minimizer with differentiable objective and constraints admits a full
Euclidean KKT multiplier vector if the problem is descent regular at that point. -/
theorem exists_isEuclideanKKTPoint_of_isLocalMinOn_of_descentRegular
    (problem : IndexedConstraintProblem ι (Fin n → ℝ) E I) (xStar : Fin n → ℝ)
    (hxStar : xStar ∈ problem.toMinimizationProblem.feasibleSet)
    (h_localMin : IsLocalMinOn problem.objective problem.toMinimizationProblem.feasibleSet xStar)
    (h_objective : DifferentiableAt ℝ problem.objective xStar)
    (h_constraints : problem.HasDifferentiableConstraintsAt xStar)
    (h_regularity : problem.IsDescentRegularAt xStar) :
    ∃ lamStar : ι → ℝ, problem.IsEuclideanKKTPoint (WithLp.toLp 2 xStar) lamStar :=
  problem.exists_isEuclideanKKTPoint_of_empty_euclideanDescentSystem xStar hxStar
    h_objective h_constraints
    (problem.euclideanDescentSystem_eq_empty_of_linearizedDescent_eq_empty xStar hxStar h_constraints
      (problem.linearizedDescent_eq_empty_of_descentRegular
        xStar h_localMin h_objective h_regularity))

/-- A feasible local minimizer with differentiable objective and constraints admits a full
KKT multiplier vector when Abadie's constraint qualification holds. -/
theorem exists_isEuclideanKKTPoint_of_isLocalMinOn_of_abadie
    (problem : IndexedConstraintProblem ι (Fin n → ℝ) E I) (xStar : Fin n → ℝ)
    (hxStar : xStar ∈ problem.toMinimizationProblem.feasibleSet)
    (h_localMin : IsLocalMinOn problem.objective problem.toMinimizationProblem.feasibleSet xStar)
    (h_objective : DifferentiableAt ℝ problem.objective xStar)
    (h_constraints : problem.HasDifferentiableConstraintsAt xStar)
    (h_cq : problem.AbadieCQAt xStar) :
    ∃ lamStar : ι → ℝ, problem.IsEuclideanKKTPoint (WithLp.toLp 2 xStar) lamStar := by
  apply problem.exists_isEuclideanKKTPoint_of_isLocalMinOn_of_descentRegular
    xStar hxStar h_localMin h_objective h_constraints
  rw [problem.isDescentRegularAt_iff, (problem.abadieCQAt_iff xStar).1 h_cq]

end ReasLib.IndexedConstraintProblem
