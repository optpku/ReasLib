/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import ReasLib.LinearAlgebra.Matrix.Rank
public import ReasLib.Optimization.Problems.StandardConstraintProblem
public import Mathlib.Analysis.Convex.Extrema
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Logic.Equiv.Fin.Basic
import ReasLib.Analysis.Convex.QuadraticAffine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Matrix quadratic programs

A symmetric matrix and a linear term define the quadratic objective, subject to
affine equalities and nonnegativity inequalities. The module relates the matrix
and indexed constraint presentations and characterizes the rank condition on
the equality matrix. Positive semidefiniteness yields convexity and makes every
feasible local minimum global. Positive definiteness gives strict convexity
and uniqueness of a global minimizer when one exists.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 9.
-/

@[expose] public section

noncomputable section

variable {n me mi : ℕ}

/-- A matrix quadratic program has a symmetric Hessian matrix `G`, a linear term `g`, equality
constraints `Aeq x = beq`, and inequality constraints `Aineq x ≥ bineq`. The finite index sets
`E = {1, ..., me}` and
`I = {me + 1, ..., me + mi}` are encoded by the row types `Fin me` and `Fin mi`. -/
structure QuadraticProgram (n me mi : ℕ) where
  G : Matrix (Fin n) (Fin n) ℝ
  hG_symm : G.IsSymm
  g : EuclideanSpace ℝ (Fin n)
  Aeq : Matrix (Fin me) (Fin n) ℝ
  beq : EuclideanSpace ℝ (Fin me)
  Aineq : Matrix (Fin mi) (Fin n) ℝ
  bineq : EuclideanSpace ℝ (Fin mi)

namespace QuadraticProgram

/-- The column-oriented constraint matrix of an equality-only quadratic program is the transpose
of the row-oriented equality block. -/
abbrev equalityConstraintMatrix {n m : ℕ} (P : QuadraticProgram n m 0) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.transpose P.Aeq

/-- An equality-only quadratic program has full equality column rank when the rank of its
column-oriented constraint matrix is the number of equality constraints. -/
def HasFullEqualityColumnRank {n m : ℕ} (P : QuadraticProgram n m 0) : Prop :=
  Matrix.rank P.equalityConstraintMatrix = m

/-- Full equality column rank is equivalent to injectivity of the map from equality multipliers
to linear combinations of the constraint columns. -/
theorem hasFullEqualityColumnRank_iff_injective {n m : ℕ} (P : QuadraticProgram n m 0) :
    P.HasFullEqualityColumnRank ↔ Function.Injective P.equalityConstraintMatrix.mulVec := by
  simpa only [HasFullEqualityColumnRank, Fintype.card_fin] using
    (Matrix.mulVec_injective_iff_rank_eq_card P.equalityConstraintMatrix).symm

/-- The quadratic objective of a quadratic program is `Q(x) = (1 / 2) xᵀ G x + gᵀ x`. -/
abbrev objective (P : QuadraticProgram n me mi) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x ↦ (1 / 2 : ℝ) * dotProduct x (P.G.mulVec x) + dotProduct P.g x

/-- The objective evaluates to the quadratic expression
`Q(x) = (1 / 2) xᵀ G x + gᵀ x`. -/
theorem objective_eq (P : QuadraticProgram n me mi) (x : EuclideanSpace ℝ (Fin n)) :
    P.objective x = (1 / 2 : ℝ) * dotProduct x (P.G.mulVec x) + dotProduct P.g x :=
  rfl

/-- The feasible set of a quadratic program consists of the points satisfying the linear
equality constraints and the linear inequality constraints. -/
def feasibleSet (P : QuadraticProgram n me mi) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | P.Aeq.mulVec x = P.beq ∧ ∀ i : Fin mi, P.bineq i ≤ (P.Aineq.mulVec x) i}

/-- Membership in `feasibleSet` is exactly the conjunction of the equality and inequality
constraints. -/
@[simp] theorem mem_feasibleSet_iff (P : QuadraticProgram n me mi) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ P.feasibleSet ↔
      P.Aeq.mulVec x = P.beq ∧ ∀ i : Fin mi, P.bineq i ≤ (P.Aineq.mulVec x) i :=
  Iff.rfl

/-- The combined residual family associated to a quadratic program uses the first
`me` indices for equality constraints and the remaining `mi` indices for inequality constraints. -/
def standardConstraint (P : QuadraticProgram n me mi) (i : Fin (me + mi))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  match finSumFinEquiv.symm i with
  | Sum.inl j => (P.Aeq.mulVec x) j - P.beq j
  | Sum.inr j => (P.Aineq.mulVec x) j - P.bineq j

/-- On the equality side, `standardConstraint` is the residual `aᵢᵀ x - bᵢ`. -/
theorem standardConstraint_castAdd_eq (P : QuadraticProgram n me mi) (i : Fin me)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.standardConstraint (Fin.castAdd mi i) x = (P.Aeq.mulVec x) i - P.beq i := by
  simp [standardConstraint, finSumFinEquiv_symm_apply_castAdd]

/-- On the inequality side, `standardConstraint` is the residual `aᵢᵀ x - bᵢ`, so the
nonnegativity condition `0 ≤ cᵢ(x)` is equivalent to
`aᵢᵀ x ≥ bᵢ`. -/
theorem standardConstraint_natAdd_eq (P : QuadraticProgram n me mi) (i : Fin mi)
    (x : EuclideanSpace ℝ (Fin n)) :
    P.standardConstraint (Fin.natAdd me i) x = (P.Aineq.mulVec x) i - P.bineq i := by
  simp [standardConstraint, finSumFinEquiv_symm_apply_natAdd]

/-- Forgetting the matrix presentation produces a standard constrained optimization
problem with contiguous equality and inequality blocks. -/
def toStandardConstrainedOptimizationProblem
    (P : QuadraticProgram n me mi) :
    StandardConstrainedOptimizationProblem n (me + mi) where
  eqCount := me
  eqCount_le := Nat.le_add_right me mi
  objective := fun x ↦ P.objective ((EuclideanSpace.equiv (Fin n) ℝ).symm x)
  constraint := fun i x ↦ P.standardConstraint i ((EuclideanSpace.equiv (Fin n) ℝ).symm x)

/-- Pulling the standard feasible set back along the Euclidean-space coordinate equivalence
recovers the original matrix-based feasible set. -/
theorem toStandardConstrainedOptimizationProblem_feasibleSet
    (P : QuadraticProgram n me mi) :
      (EuclideanSpace.equiv (Fin n) ℝ) ⁻¹'
          P.toStandardConstrainedOptimizationProblem.feasibleSet =
        P.feasibleSet := by
  ext x
  constructor
  · intro hx
    rcases
        (P.toStandardConstrainedOptimizationProblem.mem_feasibleSet_iff
          ((EuclideanSpace.equiv (Fin n) ℝ) x)).1 hx with
      ⟨heq, hineq⟩
    refine ⟨?_, ?_⟩
    · ext i
      -- The equality constraint block recovers the original equalities.
      have hiMem : Fin.castAdd mi i ∈ P.toStandardConstrainedOptimizationProblem.eqIndices := by
        simp [StandardConstrainedOptimizationProblem.eqIndices,
          QuadraticProgram.toStandardConstrainedOptimizationProblem]
      have hi := heq (Fin.castAdd mi i) hiMem
      have hi' : P.Aeq.mulVec x.ofLp i = P.beq i := by
        change P.Aeq.mulVec ((EuclideanSpace.equiv (Fin n) ℝ) x) i = P.beq i
        simpa [QuadraticProgram.toStandardConstrainedOptimizationProblem,
          QuadraticProgram.standardConstraint_castAdd_eq, sub_eq_zero] using hi
      exact hi'
    · intro i
      -- The inequality constraint block recovers the original inequalities.
      have hiMem :
          Fin.natAdd me i ∈ P.toStandardConstrainedOptimizationProblem.ineqIndices := by
        simp [StandardConstrainedOptimizationProblem.ineqIndices,
          QuadraticProgram.toStandardConstrainedOptimizationProblem]
      have hi := hineq (Fin.natAdd me i) hiMem
      have hi' : P.bineq i ≤ P.Aineq.mulVec x.ofLp i := by
        change P.bineq i ≤ P.Aineq.mulVec ((EuclideanSpace.equiv (Fin n) ℝ) x) i
        simpa [QuadraticProgram.toStandardConstrainedOptimizationProblem,
          QuadraticProgram.standardConstraint_natAdd_eq, sub_nonneg] using hi
      exact hi'
  · rintro ⟨hEq, hIneq⟩
    refine
      (P.toStandardConstrainedOptimizationProblem.mem_feasibleSet_iff
        ((EuclideanSpace.equiv (Fin n) ℝ) x)).2 ?_
    constructor
    · intro i hi
      rcases h : finSumFinEquiv.symm i with j | j
      · have hi' : i = Fin.castAdd mi j := by
          simpa using congrArg finSumFinEquiv h
        subst hi'
        -- Equality constraints come directly from the matrix equation `Aeq x = beq`.
        have hEqj : P.Aeq.mulVec x.ofLp j = P.beq j := congrArg (fun v ↦ v j) hEq
        have hEqj' : P.Aeq.mulVec ((EuclideanSpace.equiv (Fin n) ℝ) x) j = P.beq j := by
          change P.Aeq.mulVec x.ofLp j = P.beq j
          exact hEqj
        simpa [QuadraticProgram.toStandardConstrainedOptimizationProblem,
          QuadraticProgram.standardConstraint_castAdd_eq, sub_eq_zero] using hEqj'
      · have hi' : i = Fin.natAdd me j := by
          simpa using congrArg finSumFinEquiv h
        subst hi'
        exfalso
        simp [StandardConstrainedOptimizationProblem.eqIndices,
          QuadraticProgram.toStandardConstrainedOptimizationProblem] at hi
    · intro i hi
      rcases h : finSumFinEquiv.symm i with j | j
      · have hi' : i = Fin.castAdd mi j := by
          simpa using congrArg finSumFinEquiv h
        subst hi'
        exfalso
        have hij : me ≤ j := by
          simpa [StandardConstrainedOptimizationProblem.ineqIndices,
            QuadraticProgram.toStandardConstrainedOptimizationProblem] using hi
        exact Nat.not_le_of_lt j.isLt hij
      · have hi' : i = Fin.natAdd me j := by
          simpa using congrArg finSumFinEquiv h
        subst hi'
        -- Inequality constraints come directly from `Aineq x ≥ bineq`.
        have hIneq' : P.bineq j ≤ P.Aineq.mulVec ((EuclideanSpace.equiv (Fin n) ℝ) x) j := by
          change P.bineq j ≤ P.Aineq.mulVec x.ofLp j
          exact hIneq j
        simpa [QuadraticProgram.toStandardConstrainedOptimizationProblem,
          QuadraticProgram.standardConstraint_natAdd_eq, sub_nonneg] using hIneq'

/-- An affine scalar function on real coordinate space is concave on the whole space. -/
private lemma affineMapConcaveOnUniv {n : ℕ} (f : (Fin n → ℝ) →ᵃ[ℝ] ℝ) :
    ConcaveOn ℝ Set.univ f := by
  simpa only [Set.preimage_univ, Function.id_comp] using
    (concaveOn_id (𝕜 := ℝ) (β := ℝ) convex_univ).comp_affineMap f

/-- In raw coordinates the objective is the quadratic form with linear term `P.g`
and zero constant term. -/
lemma objectiveTransport_eq (P : QuadraticProgram n me mi) (x : Fin n → ℝ) :
    P.toStandardConstrainedOptimizationProblem.objective x =
      (1 / 2 : ℝ) * dotProduct x (P.G.mulVec x) + dotProduct P.g.ofLp x :=
  rfl

/-- Each standard constraint is an affine scalar map in the raw coordinates, given by its
matrix row minus the corresponding right-hand side. -/
lemma standardConstraint_affine (P : QuadraticProgram n me mi) (i : Fin (me + mi)) :
    ∃ c : (Fin n → ℝ) →ᵃ[ℝ] ℝ,
      P.toStandardConstrainedOptimizationProblem.constraint i = c := by
  rcases h : finSumFinEquiv.symm i with j | j
  · refine
      ⟨((LinearMap.proj j).comp P.Aeq.mulVecLin).toAffineMap +
          AffineMap.const ℝ (Fin n → ℝ) (-P.beq j), ?_⟩
    have hi : i = Fin.castAdd mi j := by
      simpa using congrArg finSumFinEquiv h
    subst hi
    -- The equality block is one matrix row followed by subtraction of the right-hand side.
    ext x
    change
      P.standardConstraint (Fin.castAdd mi j) ((EuclideanSpace.equiv (Fin n) ℝ).symm x) =
        (((LinearMap.proj j).comp P.Aeq.mulVecLin).toAffineMap +
          AffineMap.const ℝ (Fin n → ℝ) (-P.beq j)) x
    simp [QuadraticProgram.standardConstraint_castAdd_eq, sub_eq_add_neg]
  · refine
      ⟨((LinearMap.proj j).comp P.Aineq.mulVecLin).toAffineMap +
          AffineMap.const ℝ (Fin n → ℝ) (-P.bineq j), ?_⟩
    have hi : i = Fin.natAdd me j := by
      simpa using congrArg finSumFinEquiv h
    subst hi
    -- The inequality block has the same affine form with the inequality data.
    ext x
    change
      P.standardConstraint (Fin.natAdd me j) ((EuclideanSpace.equiv (Fin n) ℝ).symm x) =
        (((LinearMap.proj j).comp P.Aineq.mulVecLin).toAffineMap +
          AffineMap.const ℝ (Fin n → ℝ) (-P.bineq j)) x
    simp [QuadraticProgram.standardConstraint_natAdd_eq, sub_eq_add_neg]

/-- Each transported constraint is concave on the whole coordinate space because it is affine. -/
lemma standardConstraint_concave (P : QuadraticProgram n me mi) (i : Fin (me + mi)) :
    ConcaveOn ℝ Set.univ (P.toStandardConstrainedOptimizationProblem.constraint i) := by
  rcases P.standardConstraint_affine i with ⟨c, hc⟩
  rw [hc]
  exact affineMapConcaveOnUniv c

/-- For weights summing to one, the quadratic objective at a weighted combination equals the
weighted objectives minus the quadratic form of the difference scaled by `a * b / 2`. -/
private lemma objective_combo_sub_eq
    (P : QuadraticProgram n me mi) (a b : ℝ) (hab : a + b = 1)
    (x y : EuclideanSpace ℝ (Fin n)) :
    P.objective (a • x + b • y) =
      a * P.objective x + b * P.objective y -
        (a * b / 2) * dotProduct (x - y) (P.G.mulVec (x - y)) := by
  change
    (1 / 2 : ℝ) * dotProduct (a • x.ofLp + b • y.ofLp)
        (P.G.mulVec (a • x.ofLp + b • y.ofLp)) +
        dotProduct P.g.ofLp (a • x.ofLp + b • y.ofLp) =
      a * P.objective x + b * P.objective y -
        (a * b / 2) * dotProduct (x.ofLp - y.ofLp) (P.G.mulVec (x.ofLp - y.ofLp))
  rw [Matrix.dotProduct_mulVec_combo, Matrix.dotProduct_mulVec_sub_self,
    dotProduct_add, dotProduct_smul, dotProduct_smul, P.objective_eq x, P.objective_eq y]
  have hb : b = 1 - a := by linarith
  rw [hb]
  simp only [smul_eq_mul]
  ring

/-- If the quadratic objective is convex on the whole decision space, its Hessian is positive
semidefinite. -/
lemma posSemidef_of_convexOnObjective
    (P : QuadraticProgram n me mi) (hconv : ConvexOn ℝ Set.univ P.objective) :
    P.G.PosSemidef := by
  have hRaw : ConvexOn ℝ Set.univ P.toStandardConstrainedOptimizationProblem.objective := by
    have h := hconv.comp_affineMap ((EuclideanSpace.equiv (Fin n) ℝ).symm.toAffineMap)
    rw [Set.preimage_univ] at h
    exact h
  apply (convexOn_quadratic_iff_posSemidef (a := P.g.ofLp) (α := 0) P.hG_symm).mp
  convert hRaw using 1
  funext x
  rw [P.objectiveTransport_eq, add_zero, dotProduct_comm x P.g.ofLp]

/-- The associated standard problem has affine constraints and a quadratic objective. -/
theorem toStandardConstrainedOptimizationProblem_isQuadraticProgramming
    (P : QuadraticProgram n me mi) :
    P.toStandardConstrainedOptimizationProblem.IsQuadraticProgramming := by
  refine ⟨?_, ?_⟩
  · -- Each transported constraint is affine by construction from a matrix row plus a constant.
    intro i
    exact P.standardConstraint_affine i
  · -- The transported objective is the same quadratic form with zero constant term.
    refine ⟨P.G, P.g.ofLp, 0, ?_⟩
    ext x
    simp [P.objectiveTransport_eq]

/-- The feasible set of a quadratic program is convex because its constraints are affine
equalities and nonnegativity constraints on affine functions. -/
theorem convex_feasibleSet (P : QuadraticProgram n me mi) :
    Convex ℝ P.feasibleSet := by
  have hStandard : Convex ℝ P.toStandardConstrainedOptimizationProblem.feasibleSet :=
    ReasLib.Optimization.Constraints.convex_indexedFeasibleSet_of_affine_of_concave
      _ _ P.toStandardConstrainedOptimizationProblem.constraint
      (fun i _ ↦ P.standardConstraint_affine i) (fun i _ ↦ P.standardConstraint_concave i)
  rw [← P.toStandardConstrainedOptimizationProblem_feasibleSet]
  exact hStandard.affine_preimage ((EuclideanSpace.equiv (Fin n) ℝ).toAffineMap)

/-- If `G` is positive semidefinite, the quadratic objective is convex on the whole decision space. -/
theorem convexOn_objective_of_posSemidef
    (P : QuadraticProgram n me mi) (hG : P.G.PosSemidef) :
    ConvexOn ℝ Set.univ P.objective := by
  have hRaw : ConvexOn ℝ Set.univ P.toStandardConstrainedOptimizationProblem.objective := by
    have h := (convexOn_quadratic_iff_posSemidef (a := P.g.ofLp) (α := 0) P.hG_symm).mpr hG
    convert h using 1
    funext x
    rw [P.objectiveTransport_eq, add_zero, dotProduct_comm x P.g.ofLp]
  have h := hRaw.comp_affineMap ((EuclideanSpace.equiv (Fin n) ℝ).toAffineMap)
  rw [Set.preimage_univ] at h
  exact h

/-- If `G` is positive semidefinite, then every feasible local solution `xStar` of the quadratic
program is a global solution. -/
theorem isMinOn_of_isLocalMinOn_of_posSemidef
    (P : QuadraticProgram n me mi) (hG : P.G.PosSemidef)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar_mem : xStar ∈ P.feasibleSet)
    (hxStar : IsLocalMinOn P.objective P.feasibleSet xStar) :
    IsMinOn P.objective P.feasibleSet xStar := by
  -- Restrict convexity from `Set.univ` to the convex feasible set.
  exact IsMinOn.of_isLocalMinOn_of_convexOn hxStar_mem hxStar <|
    (P.convexOn_objective_of_posSemidef hG).subset (by simp) P.convex_feasibleSet

/-- If `G` is positive definite, then the quadratic objective is strictly convex on the whole
decision space. -/
theorem strictConvexOn_objective_of_posDef
    (P : QuadraticProgram n me mi) (hG : P.G.PosDef) :
    StrictConvexOn ℝ Set.univ P.objective := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  -- Positive definiteness makes the quadratic remainder strictly positive away from the diagonal.
  rw [P.objective_combo_sub_eq a b hab x y]
  refine sub_lt_self _ ?_
  have hsub :
      (((x - y : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ) ≠ 0) := by
    intro h0
    apply hxy
    ext i
    have hi : x.ofLp i + -y.ofLp i = 0 := by
      simpa [sub_eq_add_neg] using congrFun h0 i
    linarith
  refine mul_pos (div_pos (mul_pos ha hb) (by norm_num)) ?_
  simpa using
    hG.dotProduct_mulVec_pos
      (x := ((x - y : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ)) hsub

/-- If `G` is positive definite, then every feasible local solution `xStar` of the quadratic
program is a global solution. -/
theorem isMinOn_of_isLocalMinOn_of_posDef
    (P : QuadraticProgram n me mi) (hG : P.G.PosDef)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar_mem : xStar ∈ P.feasibleSet)
    (hxStar : IsLocalMinOn P.objective P.feasibleSet xStar) :
    IsMinOn P.objective P.feasibleSet xStar := by
  -- Positive definite matrices are positive semidefinite, so the convex local-to-global result
  -- applies immediately.
  exact P.isMinOn_of_isLocalMinOn_of_posSemidef hG.posSemidef hxStar_mem hxStar

/-- If `G` is positive definite, then a feasible global solution of the quadratic program is
unique. -/
theorem eq_of_isMinOn_of_posDef
    (P : QuadraticProgram n me mi) (hG : P.G.PosDef)
    {xStar yStar : EuclideanSpace ℝ (Fin n)}
    (hxStar_mem : xStar ∈ P.feasibleSet)
    (hxStar : IsMinOn P.objective P.feasibleSet xStar)
    (hyStar_mem : yStar ∈ P.feasibleSet)
    (hyStar : IsMinOn P.objective P.feasibleSet yStar) :
    xStar = yStar := by
  have hStrict :
      StrictConvexOn ℝ P.feasibleSet P.objective := by
    -- Restrict strict convexity from the whole space to the feasible set.
    exact
      (P.strictConvexOn_objective_of_posDef hG).subset (by simp) P.convex_feasibleSet
  exact hStrict.eq_of_isMinOn hxStar hyStar hxStar_mem hyStar_mem

/-- If `G` is indefinite, written explicitly as neither `G` nor `-G` positive semidefinite,
then the quadratic objective fails to be convex on the whole decision space. -/
theorem not_convexOn_objective_of_indefinite
    (P : QuadraticProgram n me mi)
    (h_not_posSemidef : ¬ P.G.PosSemidef)
    (_h_not_negSemidef : ¬ (-P.G).PosSemidef) :
    ¬ ConvexOn ℝ Set.univ P.objective := by
  intro hconv
  exact h_not_posSemidef (P.posSemidef_of_convexOnObjective hconv)

end QuadraticProgram

end
