module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.PNat.Basic
public import ReasLib.Optimization.Problems.StructuredObjective

/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

@[expose] public section

noncomputable section

variable {n m : ℕ+}

/-- The data of a simplex saddle-point problem consists of a matrix
`A : ℝⁿ → ℝᵐ` and linear terms `c ∈ ℝⁿ` and `b ∈ ℝᵐ`. -/
structure SimplexSaddlePointProblem (n m : ℕ+) where
  /-- The matrix `A : ℝⁿ → ℝᵐ` defining the bilinear coupling term. -/
  matrix : Matrix (Fin (m : ℕ)) (Fin (n : ℕ)) ℝ
  /-- The primal linear term `c ∈ ℝⁿ`. -/
  primalLinearTerm : EuclideanSpace ℝ (Fin (n : ℕ))
  /-- The dual linear term `b ∈ ℝᵐ`. -/
  dualLinearTerm : EuclideanSpace ℝ (Fin (m : ℕ))

namespace SimplexSaddlePointProblem

/-- The canonical Euclidean linear map induced by the matrix `A`. -/
abbrev linearMap (problem : SimplexSaddlePointProblem n m) :
    EuclideanSpace ℝ (Fin (n : ℕ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m : ℕ)) :=
  problem.matrix.toEuclideanLin

/-- The Euclidean-coordinate preimage of `stdSimplex ℝ ι` is compact. -/
private theorem euclideanPreimageStdSimplexIsCompact
    (ι : Type*) [Fintype ι] :
    IsCompact ((EuclideanSpace.equiv ι ℝ) ⁻¹' stdSimplex ℝ ι) := by
  -- Transport compactness across the coordinate homeomorphism.
  simpa using
    (EuclideanSpace.equiv ι ℝ).toHomeomorph.isCompact_preimage.2 (isCompact_stdSimplex ℝ ι)

/-- The Euclidean-coordinate preimage of `stdSimplex ℝ ι` is closed. -/
private theorem euclideanPreimageStdSimplexIsClosed
    (ι : Type*) [Fintype ι] :
    IsClosed ((EuclideanSpace.equiv ι ℝ) ⁻¹' stdSimplex ℝ ι) := by
  -- Closedness is likewise transported through the coordinate homeomorphism.
  simpa using
    (EuclideanSpace.equiv ι ℝ).toHomeomorph.isClosed_preimage.2 (isClosed_stdSimplex ℝ ι)

/-- The Euclidean-coordinate preimage of `stdSimplex ℝ ι` is convex. -/
private theorem euclideanPreimageStdSimplexConvex
    (ι : Type*) [Fintype ι] :
    Convex ℝ ((EuclideanSpace.equiv ι ℝ) ⁻¹' stdSimplex ℝ ι) := by
  -- Convexity is preserved under preimage by the coordinate linear equivalence.
  simpa using
    (convex_stdSimplex ℝ ι).linear_preimage (EuclideanSpace.equiv ι ℝ).toLinearEquiv.toLinearMap

/-- The primal linear term is continuous on the Euclidean simplex
preimage. -/
private theorem smoothPartContinuousOn (problem : SimplexSaddlePointProblem n m) :
    ContinuousOn
      (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin (n : ℕ))) problem.primalLinearTerm)
      ((EuclideanSpace.equiv (Fin (n : ℕ)) ℝ) ⁻¹' stdSimplex ℝ (Fin (n : ℕ))) := by
  -- A continuous linear functional stays continuous when restricted to the feasible set.
  simpa using
    (InnerProductSpace.toDualMap ℝ
      (EuclideanSpace ℝ (Fin (n : ℕ))) problem.primalLinearTerm).continuous.continuousOn

/-- The primal linear term is convex on the Euclidean simplex
preimage. -/
private theorem smoothPartConvexOn (problem : SimplexSaddlePointProblem n m) :
    ConvexOn ℝ
      ((EuclideanSpace.equiv (Fin (n : ℕ)) ℝ) ⁻¹' stdSimplex ℝ (Fin (n : ℕ)))
      (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin (n : ℕ))) problem.primalLinearTerm) := by
  -- Linear functionals are convex on every convex set, so we reuse the simplex preimage geometry.
  simpa using
    (InnerProductSpace.toDualMap ℝ
      (EuclideanSpace ℝ (Fin (n : ℕ))) problem.primalLinearTerm).toLinearMap.convexOn
      (euclideanPreimageStdSimplexConvex (ι := Fin (n : ℕ)))

/-- The negated dual linear term is continuous on the Euclidean
simplex preimage. -/
private theorem dualPenaltyContinuousOn (problem : SimplexSaddlePointProblem n m) :
    ContinuousOn
      (-InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin (m : ℕ))) problem.dualLinearTerm)
      ((EuclideanSpace.equiv (Fin (m : ℕ)) ℝ) ⁻¹' stdSimplex ℝ (Fin (m : ℕ))) := by
  -- Negating a continuous linear functional preserves continuity on the feasible set.
  exact
    (-InnerProductSpace.toDualMap ℝ
      (EuclideanSpace ℝ (Fin (m : ℕ))) problem.dualLinearTerm).continuous.continuousOn

/-- The negated dual linear term is convex on the Euclidean simplex
preimage. -/
private theorem dualPenaltyConvexOn (problem : SimplexSaddlePointProblem n m) :
    ConvexOn ℝ
      ((EuclideanSpace.equiv (Fin (m : ℕ)) ℝ) ⁻¹' stdSimplex ℝ (Fin (m : ℕ)))
      (-InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin (m : ℕ))) problem.dualLinearTerm) := by
  -- The negative of a linear functional is still linear, hence convex on the dual feasible set.
  exact
    (-InnerProductSpace.toDualMap ℝ
      (EuclideanSpace ℝ (Fin (m : ℕ))) problem.dualLinearTerm).toLinearMap.convexOn
      (euclideanPreimageStdSimplexConvex (ι := Fin (m : ℕ)))

/-- The matrix `A` and affine terms `c` and `b` induce a structured objective model on the
Euclidean preimages of the primal and dual standard simplices. Its smooth term is
`⟪c, ·⟫`, its dual penalty is `-⟪b, ·⟫`, and the coupling sends `x` to `⟪Ax, ·⟫`. -/
def toStructuredObjectiveModel (problem : SimplexSaddlePointProblem n m) :
    StructuredObjectiveModel (EuclideanSpace ℝ (Fin (n : ℕ))) (EuclideanSpace ℝ (Fin (m : ℕ))) where
  primalSet := (EuclideanSpace.equiv (Fin (n : ℕ)) ℝ) ⁻¹' stdSimplex ℝ (Fin (n : ℕ))
  primalSet_bounded := by
    exact (euclideanPreimageStdSimplexIsCompact (ι := Fin (n : ℕ))).isBounded
  primalSet_closed := by exact euclideanPreimageStdSimplexIsClosed (ι := Fin (n : ℕ))
  primalSet_convex := by exact euclideanPreimageStdSimplexConvex (ι := Fin (n : ℕ))
  dualSet := (EuclideanSpace.equiv (Fin (m : ℕ)) ℝ) ⁻¹' stdSimplex ℝ (Fin (m : ℕ))
  dualSet_bounded := by
    exact (euclideanPreimageStdSimplexIsCompact (ι := Fin (m : ℕ))).isBounded
  dualSet_closed := by exact euclideanPreimageStdSimplexIsClosed (ι := Fin (m : ℕ))
  dualSet_convex := by exact euclideanPreimageStdSimplexConvex (ι := Fin (m : ℕ))
  smoothPart :=
    InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin (n : ℕ))) problem.primalLinearTerm
  dualPenalty :=
    -InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin (m : ℕ))) problem.dualLinearTerm
  linearMap :=
    (InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin (m : ℕ)))).toContinuousLinearEquiv.toContinuousLinearMap.comp
      problem.linearMap.toContinuousLinearMap
  smoothPart_continuous := by exact smoothPartContinuousOn problem
  smoothPart_convex := by exact smoothPartConvexOn problem
  dualPenalty_continuous := by exact dualPenaltyContinuousOn problem
  dualPenalty_convex := by exact dualPenaltyConvexOn problem

/-- The simplex saddle-function
`(x, u) ↦ ⟪A x, u⟫ + ⟪c, x⟫ + ⟪b, u⟫` on `Δ_n × Δ_m`. -/
def saddleFunction (problem : SimplexSaddlePointProblem n m) :
    stdSimplex ℝ (Fin (n : ℕ)) → stdSimplex ℝ (Fin (m : ℕ)) → ℝ :=
  fun x u ↦
    dotProduct (problem.matrix.mulVec x.1) u.1 +
      dotProduct problem.primalLinearTerm.ofLp x.1 +
      dotProduct problem.dualLinearTerm.ofLp u.1

/-- The primal nonsmooth objective
`x ↦ ⟪c, x⟫ + max_j {⟪a_j, x⟫ + b^(j)}` on `Δ_n`. -/
def primalObjective (problem : SimplexSaddlePointProblem n m) :
    stdSimplex ℝ (Fin (n : ℕ)) → ℝ :=
  fun x ↦
    dotProduct problem.primalLinearTerm.ofLp x.1 +
      Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin (m : ℕ) ↦ dotProduct (problem.matrix j) x.1 + problem.dualLinearTerm.ofLp j)

/-- The dual nonsmooth objective
`u ↦ ⟪b, u⟫ + min_i {⟪\hat a_i, u⟫ + c^(i)}` on `Δ_m`. -/
def dualObjective (problem : SimplexSaddlePointProblem n m) :
    stdSimplex ℝ (Fin (m : ℕ)) → ℝ :=
  fun u ↦
    dotProduct problem.dualLinearTerm.ofLp u.1 +
      Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin (n : ℕ) ↦
          dotProduct (problem.matrix.transpose i) u.1 + problem.primalLinearTerm.ofLp i)

/-- Evaluating the simplex saddle function gives the bilinear term `⟪A x, u⟫` together with the
linear contributions `⟪c, x⟫` and `⟪b, u⟫`. -/
theorem saddleFunction_apply (problem : SimplexSaddlePointProblem n m)
    (x : stdSimplex ℝ (Fin (n : ℕ))) (u : stdSimplex ℝ (Fin (m : ℕ))) :
    problem.saddleFunction x u =
      dotProduct (problem.matrix.mulVec x.1) u.1 +
        dotProduct problem.primalLinearTerm.ofLp x.1 +
        dotProduct problem.dualLinearTerm.ofLp u.1 :=
  rfl

/-- The primal nonsmooth objective equals the row-wise maximum
`⟪c, x⟫ + max_j {⟪a_j, x⟫ + b^(j)}`, where `a_j` is the `j`-th row of `A`. -/
theorem primalObjective_eq_max_rows (problem : SimplexSaddlePointProblem n m)
    (x : stdSimplex ℝ (Fin (n : ℕ))) :
    problem.primalObjective x =
      dotProduct problem.primalLinearTerm.ofLp x.1 +
        Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin (m : ℕ) ↦
            dotProduct (problem.matrix j) x.1 + problem.dualLinearTerm.ofLp j) :=
  rfl

/-- The dual nonsmooth objective equals the column-wise minimum
`⟪b, u⟫ + min_i {⟪\hat a_i, u⟫ + c^(i)}`, where `\hat a_i` is the `i`-th column of `A`. -/
theorem dualObjective_eq_min_columns (problem : SimplexSaddlePointProblem n m)
    (u : stdSimplex ℝ (Fin (m : ℕ))) :
    problem.dualObjective u =
      dotProduct problem.dualLinearTerm.ofLp u.1 +
        Finset.univ.inf' Finset.univ_nonempty
          (fun i : Fin (n : ℕ) ↦
            dotProduct (problem.matrix.transpose i) u.1 + problem.primalLinearTerm.ofLp i) :=
  rfl

end SimplexSaddlePointProblem

end
