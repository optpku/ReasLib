/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.PNat.Basic
public import ReasLib.Optimization.Problems.StructuredObjective
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.LinearAlgebra.Pi
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Convex.StdSimplex
import ReasLib.Analysis.Convex.StdSimplexMax
public import ReasLib.Analysis.Convex.StandardSimplex

/-!
# Saddle-point problems on simplices

A matrix and two linear terms define a bilinear-affine payoff on the
product of two standard simplices. Maximizing over the dual simplex
gives a primal objective expressed using the maximum over rows.
Minimizing over the primal simplex gives a dual objective expressed
using the minimum over columns.

The module constructs the corresponding structured objective and shows
that the infimum of the primal objective equals the matrix-game value,
which bounds the supremum of the dual objective from above.

## References

* Yurii Nesterov, *Lectures on Convex Optimization* (2018), Chapter 6.
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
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

/-- The Euclidean-coordinate preimage of `standardSimplex ℝ ι` is compact. -/
private theorem euclideanPreimageStdSimplexIsCompact
    (ι : Type*) [Fintype ι] :
    IsCompact ((EuclideanSpace.equiv ι ℝ) ⁻¹' standardSimplex ℝ ι) := by
  -- Transport compactness across the coordinate homeomorphism.
  simpa using
    (EuclideanSpace.equiv ι ℝ).toHomeomorph.isCompact_preimage.2 (isCompact_standardSimplex ℝ ι)

/-- The Euclidean-coordinate preimage of `standardSimplex ℝ ι` is closed. -/
private theorem euclideanPreimageStdSimplexIsClosed
    (ι : Type*) [Fintype ι] :
    IsClosed ((EuclideanSpace.equiv ι ℝ) ⁻¹' standardSimplex ℝ ι) := by
  -- Closedness is likewise transported through the coordinate homeomorphism.
  simpa using
    (EuclideanSpace.equiv ι ℝ).toHomeomorph.isClosed_preimage.2 (isClosed_standardSimplex ℝ ι)

/-- The Euclidean-coordinate preimage of `standardSimplex ℝ ι` is convex. -/
private theorem euclideanPreimageStdSimplexConvex
    (ι : Type*) [Fintype ι] :
    Convex ℝ ((EuclideanSpace.equiv ι ℝ) ⁻¹' standardSimplex ℝ ι) := by
  -- Convexity is preserved under preimage by the coordinate linear equivalence.
  simpa using
    (convex_standardSimplex ℝ ι).linear_preimage (EuclideanSpace.equiv ι ℝ).toLinearEquiv.toLinearMap

/-- The primal linear term is continuous on the Euclidean simplex
preimage. -/
private theorem smoothPartContinuousOn (problem : SimplexSaddlePointProblem n m) :
    ContinuousOn
      (InnerProductSpace.toDualMap ℝ (EuclideanSpace ℝ (Fin (n : ℕ))) problem.primalLinearTerm)
      ((EuclideanSpace.equiv (Fin (n : ℕ)) ℝ) ⁻¹' standardSimplex ℝ (Fin (n : ℕ))) := by
  -- A continuous linear functional stays continuous when restricted to the feasible set.
  simpa using
    (InnerProductSpace.toDualMap ℝ
      (EuclideanSpace ℝ (Fin (n : ℕ))) problem.primalLinearTerm).continuous.continuousOn

/-- The primal linear term is convex on the Euclidean simplex
preimage. -/
private theorem smoothPartConvexOn (problem : SimplexSaddlePointProblem n m) :
    ConvexOn ℝ
      ((EuclideanSpace.equiv (Fin (n : ℕ)) ℝ) ⁻¹' standardSimplex ℝ (Fin (n : ℕ)))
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
      ((EuclideanSpace.equiv (Fin (m : ℕ)) ℝ) ⁻¹' standardSimplex ℝ (Fin (m : ℕ))) := by
  -- Negating a continuous linear functional preserves continuity on the feasible set.
  exact
    (-InnerProductSpace.toDualMap ℝ
      (EuclideanSpace ℝ (Fin (m : ℕ))) problem.dualLinearTerm).continuous.continuousOn

/-- The negated dual linear term is convex on the Euclidean simplex
preimage. -/
private theorem dualPenaltyConvexOn (problem : SimplexSaddlePointProblem n m) :
    ConvexOn ℝ
      ((EuclideanSpace.equiv (Fin (m : ℕ)) ℝ) ⁻¹' standardSimplex ℝ (Fin (m : ℕ)))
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
  primalSet := (EuclideanSpace.equiv (Fin (n : ℕ)) ℝ) ⁻¹' standardSimplex ℝ (Fin (n : ℕ))
  primalSet_bounded := by
    exact (euclideanPreimageStdSimplexIsCompact (ι := Fin (n : ℕ))).isBounded
  primalSet_closed := by exact euclideanPreimageStdSimplexIsClosed (ι := Fin (n : ℕ))
  primalSet_convex := by exact euclideanPreimageStdSimplexConvex (ι := Fin (n : ℕ))
  dualSet := (EuclideanSpace.equiv (Fin (m : ℕ)) ℝ) ⁻¹' standardSimplex ℝ (Fin (m : ℕ))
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
    standardSimplex ℝ (Fin (n : ℕ)) → standardSimplex ℝ (Fin (m : ℕ)) → ℝ :=
  fun x u ↦
    dotProduct (problem.matrix.mulVec x.1) u.1 +
      dotProduct problem.primalLinearTerm.ofLp x.1 +
      dotProduct problem.dualLinearTerm.ofLp u.1

/-- The primal nonsmooth objective
`x ↦ ⟪c, x⟫ + max_j {⟪a_j, x⟫ + b^(j)}` on `Δ_n`. -/
def primalObjective (problem : SimplexSaddlePointProblem n m) :
    standardSimplex ℝ (Fin (n : ℕ)) → ℝ :=
  fun x ↦
    dotProduct problem.primalLinearTerm.ofLp x.1 +
      Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin (m : ℕ) ↦ dotProduct (problem.matrix j) x.1 + problem.dualLinearTerm.ofLp j)

/-- The dual nonsmooth objective
`u ↦ ⟪b, u⟫ + min_i {⟪\hat a_i, u⟫ + c^(i)}` on `Δ_m`. -/
def dualObjective (problem : SimplexSaddlePointProblem n m) :
    standardSimplex ℝ (Fin (m : ℕ)) → ℝ :=
  fun u ↦
    dotProduct problem.dualLinearTerm.ofLp u.1 +
      Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin (n : ℕ) ↦
          dotProduct (problem.matrix.transpose i) u.1 + problem.primalLinearTerm.ofLp i)

/-- Evaluating the simplex saddle function gives the bilinear term `⟪A x, u⟫` together with the
linear contributions `⟪c, x⟫` and `⟪b, u⟫`. -/
theorem saddleFunction_apply (problem : SimplexSaddlePointProblem n m)
    (x : standardSimplex ℝ (Fin (n : ℕ))) (u : standardSimplex ℝ (Fin (m : ℕ))) :
    problem.saddleFunction x u =
      dotProduct (problem.matrix.mulVec x.1) u.1 +
        dotProduct problem.primalLinearTerm.ofLp x.1 +
        dotProduct problem.dualLinearTerm.ofLp u.1 :=
  rfl

/-- The primal nonsmooth objective equals the row-wise maximum
`⟪c, x⟫ + max_j {⟪a_j, x⟫ + b^(j)}`, where `a_j` is the `j`-th row of `A`. -/
theorem primalObjective_eq_max_rows (problem : SimplexSaddlePointProblem n m)
    (x : standardSimplex ℝ (Fin (n : ℕ))) :
    problem.primalObjective x =
      dotProduct problem.primalLinearTerm.ofLp x.1 +
        Finset.univ.sup' Finset.univ_nonempty
          (fun j : Fin (m : ℕ) ↦
            dotProduct (problem.matrix j) x.1 + problem.dualLinearTerm.ofLp j) :=
  rfl

/-- The dual nonsmooth objective equals the column-wise minimum
`⟪b, u⟫ + min_i {⟪\hat a_i, u⟫ + c^(i)}`, where `\hat a_i` is the `i`-th column of `A`. -/
theorem dualObjective_eq_min_columns (problem : SimplexSaddlePointProblem n m)
    (u : standardSimplex ℝ (Fin (m : ℕ))) :
    problem.dualObjective u =
      dotProduct problem.dualLinearTerm.ofLp u.1 +
        Finset.univ.inf' Finset.univ_nonempty
          (fun i : Fin (n : ℕ) ↦
            dotProduct (problem.matrix.transpose i) u.1 + problem.primalLinearTerm.ofLp i) :=
  rfl

end SimplexSaddlePointProblem

namespace SimplexMatrixGame

open ReasLib.Analysis.Convex
open scoped BigOperators

/-- The infimum over primal simplex vectors of the supremum of the affine bilinear
payoff over dual simplex vectors. -/
noncomputable def value (n m : ℕ)
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (c : Fin n → ℝ) (b : Fin m → ℝ) : ℝ :=
  sInf
    ((fun x =>
        sSup
          ((fun u =>
              (∑ i, (A x) i * u i) + (∑ i, c i * x i) + (∑ i, b i * u i)) ''
            standardSimplex ℝ (Fin m))) ''
      standardSimplex ℝ (Fin n))

/-- The primal linear term plus the supremum of the row payoffs,
including each row’s dual affine coefficient. -/
noncomputable def primalObjective (n m : ℕ)
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (c : Fin n → ℝ) (b : Fin m → ℝ) :
    (Fin n → ℝ) → ℝ :=
  fun x =>
    (∑ i, c i * x i) +
      sSup ((fun j => (A x) j + b j) '' (Set.univ : Set (Fin m)))

/-- The dual linear term plus the infimum of the column payoffs,
including each column’s primal affine coefficient. -/
noncomputable def dualObjective (n m : ℕ)
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (c : Fin n → ℝ) (b : Fin m → ℝ) :
    (Fin m → ℝ) → ℝ :=
  fun u =>
    (∑ j, b j * u j) +
      sInf
        ((fun i =>
            (∑ j, (A (fun k => if k = i then (1 : ℝ) else 0)) j * u j) + c i) ''
          (Set.univ : Set (Fin n)))

/-- Expanding the bilinear form `x ↦ ∑ j, (A x) j * u j` on the standard basis. -/
private lemma sum_Ax_mul_eq_sum_basis {n m : ℕ} (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (u : Fin m → ℝ) (x : Fin n → ℝ) :
    ∑ j, (A x) j * u j =
      ∑ i, (∑ j, (A (fun k => if k = i then (1 : ℝ) else 0)) j * u j) * x i := by
  classical
  have hAx :
      A x =
        ∑ i, x i • A (fun k => if k = i then (1 : ℝ) else 0) := by
    simpa [eq_comm] using (LinearMap.pi_apply_eq_sum_univ (f := A) x)
  calc
    ∑ j, (A x) j * u j =
        ∑ j, (∑ i, x i * (A (fun k => if k = i then (1 : ℝ) else 0)) j) * u j := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          simp [hAx, Pi.smul_apply, smul_eq_mul]
    _ = ∑ j, ∑ i, x i * (A (fun k => if k = i then (1 : ℝ) else 0)) j * u j := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          calc
            (∑ i, x i * (A (fun k => if k = i then (1 : ℝ) else 0)) j) * u j
                = u j * ∑ i, x i * (A (fun k => if k = i then (1 : ℝ) else 0)) j := by
                    ring
            _ =
                ∑ i, u j * (x i * (A (fun k => if k = i then (1 : ℝ) else 0)) j) := by
                    simpa using
                      (Finset.mul_sum (s := (Finset.univ : Finset (Fin n))) (a := u j)
                        (f := fun i => x i * (A (fun k => if k = i then (1 : ℝ) else 0)) j))
            _ =
                ∑ i, x i * (A (fun k => if k = i then (1 : ℝ) else 0)) j * u j := by
                    refine Finset.sum_congr rfl ?_
                    intro i hi
                    ring
    _ = ∑ i, ∑ j, x i * (A (fun k => if k = i then (1 : ℝ) else 0)) j * u j := by
          simpa using (Finset.sum_comm)
    _ = ∑ i, x i * ∑ j, (A (fun k => if k = i then (1 : ℝ) else 0)) j * u j := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          calc
            ∑ j, x i * (A (fun k => if k = i then (1 : ℝ) else 0)) j * u j
                = ∑ j, x i * ((A (fun k => if k = i then (1 : ℝ) else 0)) j * u j) := by
                    refine Finset.sum_congr rfl ?_
                    intro j hj
                    ring
            _ =
                x i * ∑ j, (A (fun k => if k = i then (1 : ℝ) else 0)) j * u j := by
                    symm
                    simpa using
                      (Finset.mul_sum (s := (Finset.univ : Finset (Fin m))) (a := x i)
                        (f := fun j => (A (fun k => if k = i then (1 : ℝ) else 0)) j * u j))
    _ = ∑ i, (∑ j, (A (fun k => if k = i then (1 : ℝ) else 0)) j * u j) * x i := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          ring

/-- Rewriting the dual objective as an infimum over the standard simplex. -/
lemma dualObjective_eq_sInf (n m : ℕ)
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (c : Fin n → ℝ) (b : Fin m → ℝ)
    (u : Fin m → ℝ) (hne : (standardSimplex ℝ (Fin n)).Nonempty) :
    dualObjective n m A c b u =
      sInf
        ((fun x : Fin n → ℝ =>
              (∑ j, (A x) j * u j) + (∑ i, c i * x i) + (∑ j, b j * u j)) ''
          standardSimplex ℝ (Fin n)) := by
  classical
  set r : Fin n → ℝ := fun i =>
      (∑ j, (A (fun k => if k = i then (1 : ℝ) else 0)) j * u j) + c i
  have hlin :
      (fun x : Fin n → ℝ => ∑ i, r i * x i) =
        fun x => (∑ j, (A x) j * u j) + (∑ i, c i * x i) := by
    funext x
    have hAx : ∑ j, (A x) j * u j =
        ∑ i, (∑ j, (A (fun k => if k = i then (1 : ℝ) else 0)) j * u j) * x i :=
      sum_Ax_mul_eq_sum_basis (A := A) (u := u) (x := x)
    calc
      ∑ i, r i * x i
          = ∑ i, ((∑ j, (A (fun k => if k = i then (1 : ℝ) else 0)) j * u j) + c i) * x i := by
              simp [r]
      _ =
          ∑ i, (∑ j, (A (fun k => if k = i then (1 : ℝ) else 0)) j * u j) * x i +
            ∑ i, c i * x i := by
              simp [add_mul, Finset.sum_add_distrib]
      _ = (∑ j, (A x) j * u j) + (∑ i, c i * x i) := by
              simp [hAx.symm]
  set S : Set ℝ := (fun x : Fin n → ℝ => ∑ i, r i * x i) '' standardSimplex ℝ (Fin n) with hS
  have hS_bdd : BddBelow S := by
    set T : Set ℝ := (fun i : Fin n => r i) '' (Set.univ : Set (Fin n)) with hT
    refine ⟨sInf T, ?_⟩
    intro y hy
    rcases hy with ⟨x, hx, rfl⟩
    have h := sInf_range_le_weighted_sum (r := r) x hx
    simpa [hT, Set.image_univ] using h
  have hconst :
      sInf ((fun x => (∑ j, b j * u j) + ∑ i, r i * x i) '' standardSimplex ℝ (Fin n)) =
        (∑ j, b j * u j) + sInf S := by
    have hS_nonempty : S.Nonempty := by
      rcases hne with ⟨x, hx⟩
      exact ⟨_, ⟨x, hx, rfl⟩⟩
    simpa [S, Set.image_image, Function.comp_def] using
      (((OrderIso.addLeft (∑ j, b j * u j)).map_csInf' hS_nonempty hS_bdd).symm)
  have hInf : sInf (Set.range fun i : Fin n => r i) = sInf S := by
    simpa [S, Set.image_univ] using (sInf_stdSimplex_weighted_sum (r := r)).symm
  calc
    dualObjective n m A c b u =
        (∑ j, b j * u j) +
          sInf ((fun i : Fin n => r i) '' (Set.univ : Set (Fin n))) := by
          simp [dualObjective, r]
    _ = (∑ j, b j * u j) + sInf S := by
          simp [Set.image_univ, hInf]
    _ =
        sInf
          ((fun x => (∑ j, b j * u j) + ∑ i, r i * x i) '' standardSimplex ℝ (Fin n)) := by
          symm
          exact hconst
    _ =
        sInf
          ((fun x : Fin n → ℝ =>
              (∑ j, (A x) j * u j) + (∑ i, c i * x i) + (∑ j, b j * u j)) ''
            standardSimplex ℝ (Fin n)) := by
          refine congrArg sInf ?_
          refine Set.image_congr ?_
          intro x hx
          have hlinx := congrArg (fun f => f x) hlin
          simp [hlinx, add_left_comm, add_comm]

/-- Pointwise weak duality for a fixed dual vector in the simplex. -/
lemma dualObjective_le_value (n m : ℕ)
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (c : Fin n → ℝ) (b : Fin m → ℝ)
    (u : Fin m → ℝ) (hu : u ∈ standardSimplex ℝ (Fin m)) (hne : (standardSimplex ℝ (Fin n)).Nonempty) :
    dualObjective n m A c b u ≤ value n m A c b := by
  classical
  have hne_img :
      ((fun x =>
          sSup
            ((fun u' =>
                (∑ i, (A x) i * u' i) + (∑ i, c i * x i) + (∑ i, b i * u' i)) ''
              standardSimplex ℝ (Fin m))) '' standardSimplex ℝ (Fin n)).Nonempty := by
    rcases hne with ⟨x, hx⟩
    exact ⟨_, ⟨x, hx, rfl⟩⟩
  refine le_csInf hne_img ?_
  intro y hy
  rcases hy with ⟨x, hx, rfl⟩
  set r : Fin n → ℝ := fun i =>
      (∑ j, (A (fun k => if k = i then (1 : ℝ) else 0)) j * u j) + c i
  have hsum :
      ∑ i, (∑ j, (A (fun k => if k = i then (1 : ℝ) else 0)) j * u j) * x i =
        ∑ j, (A x) j * u j := by
    symm
    exact sum_Ax_mul_eq_sum_basis (A := A) (u := u) (x := x)
  have hAx :
      ∑ i, r i * x i = (∑ j, (A x) j * u j) + (∑ i, c i * x i) := by
    calc
      ∑ i, r i * x i
          = ∑ i, ((∑ j, (A (fun k => if k = i then (1 : ℝ) else 0)) j * u j) + c i) * x i := by
              simp [r]
      _ =
          ∑ i, (∑ j, (A (fun k => if k = i then (1 : ℝ) else 0)) j * u j) * x i +
            ∑ i, c i * x i := by
              simp [add_mul, Finset.sum_add_distrib]
      _ = (∑ j, (A x) j * u j) + ∑ i, c i * x i := by
              simp [hsum, add_comm]
  have hcoeff :
      sInf ((fun i : Fin n => r i) '' (Set.univ : Set (Fin n))) ≤
        (∑ j, (A x) j * u j) + (∑ i, c i * x i) := by
    have h := sInf_range_le_weighted_sum (r := r) x hx
    simpa [hAx, Set.image_univ] using h
  have hle_payoff :
      dualObjective n m A c b u ≤
        (∑ j, (A x) j * u j) + (∑ i, c i * x i) + (∑ j, b j * u j) := by
    calc
      dualObjective n m A c b u
          = (∑ j, b j * u j) +
              sInf ((fun i : Fin n => r i) '' (Set.univ : Set (Fin n))) := by
                simp [dualObjective, r]
      _ ≤ (∑ j, b j * u j) + ((∑ j, (A x) j * u j) + (∑ i, c i * x i)) := by
            have h := add_le_add_left hcoeff (∑ j, b j * u j)
            simpa [add_comm, add_left_comm, add_assoc] using h
      _ = (∑ j, (A x) j * u j) + (∑ i, c i * x i) + (∑ j, b j * u j) := by
            ring
  set r' : Fin m → ℝ := fun j => (A x) j + b j
  have hbdd :
      BddAbove
        ((fun u' =>
            (∑ j, (A x) j * u' j) + (∑ i, c i * x i) + (∑ j, b j * u' j)) ''
          standardSimplex ℝ (Fin m)) := by
    refine ⟨(∑ i, c i * x i) + sSup ((fun j : Fin m => r' j) '' (Set.univ : Set (Fin m))), ?_⟩
    intro y hy
    rcases hy with ⟨u', hu', rfl⟩
    have hlin :
        (∑ j, (A x) j * u' j) + (∑ j, b j * u' j) = ∑ j, r' j * u' j := by
      calc
        (∑ j, (A x) j * u' j) + (∑ j, b j * u' j)
            = ∑ j, (A x) j * u' j + ∑ j, b j * u' j := rfl
        _ = ∑ j, ((A x) j * u' j + b j * u' j) := by
              symm
              simpa using
                (Finset.sum_add_distrib (s := (Finset.univ : Finset (Fin m)))
                  (f := fun j => (A x) j * u' j) (g := fun j => b j * u' j))
        _ = ∑ j, ((A x) j + b j) * u' j := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              simp [add_mul]
        _ = ∑ j, r' j * u' j := by simp [r']
    have hle_lin :
        ∑ j, r' j * u' j ≤ sSup ((fun j : Fin m => r' j) '' (Set.univ : Set (Fin m))) := by
      simpa [Set.image_univ] using (weighted_sum_le_sSup_range (r := r') u' hu')
    have hrewrite :
        (∑ j, (A x) j * u' j) + (∑ i, c i * x i) + (∑ j, b j * u' j) =
          (∑ i, c i * x i) + ∑ j, r' j * u' j := by
      calc
        (∑ j, (A x) j * u' j) + (∑ i, c i * x i) + (∑ j, b j * u' j)
            = (∑ i, c i * x i) + ((∑ j, (A x) j * u' j) + (∑ j, b j * u' j)) := by
                ring
        _ = (∑ i, c i * x i) + ∑ j, r' j * u' j := by simp [hlin]
    calc
      (∑ j, (A x) j * u' j) + (∑ i, c i * x i) + (∑ j, b j * u' j)
          = (∑ i, c i * x i) + ∑ j, r' j * u' j := hrewrite
      _ ≤ (∑ i, c i * x i) + sSup ((fun j : Fin m => r' j) '' (Set.univ : Set (Fin m))) :=
            by
              have h := add_le_add_left hle_lin (∑ i, c i * x i)
              simpa [add_comm, add_left_comm, add_assoc] using h
  have hle_sup :
      (∑ j, (A x) j * u j) + (∑ i, c i * x i) + (∑ j, b j * u j) ≤
        sSup
          ((fun u' =>
              (∑ j, (A x) j * u' j) + (∑ i, c i * x i) + (∑ j, b j * u' j)) ''
            standardSimplex ℝ (Fin m)) := by
    exact le_csSup hbdd ⟨u, hu, rfl⟩
  exact hle_payoff.trans hle_sup

/-- Weak duality: the dual value is bounded above by the saddle-point value. -/
lemma sSup_dualObjective_le_value (n m : ℕ)
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (c : Fin n → ℝ) (b : Fin m → ℝ)
    (hm : 0 < m) (hne : (standardSimplex ℝ (Fin n)).Nonempty) :
    sSup ((dualObjective n m A c b) '' standardSimplex ℝ (Fin m)) ≤
      value n m A c b := by
  classical
  have hne_m : (standardSimplex ℝ (Fin m)).Nonempty := stdSimplex_nonempty_of_pos hm
  have hne_img :
      ((dualObjective n m A c b) '' standardSimplex ℝ (Fin m)).Nonempty := by
    rcases hne_m with ⟨u, hu⟩
    exact ⟨_, ⟨u, hu, rfl⟩⟩
  refine csSup_le hne_img ?_
  intro y hy
  rcases hy with ⟨u, hu, rfl⟩
  exact
    dualObjective_le_value (n := n) (m := m) (A := A) (c := c) (b := b)
      (u := u) hu hne

/-- For positive primal and dual dimensions, the simplex matrix-game value equals the
infimum of the primal objective and bounds the supremum of the dual objective from above. -/
theorem value_eq_primal_and_dual_le (n m : ℕ)
    (A : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (c : Fin n → ℝ) (b : Fin m → ℝ) (hn : 0 < n)
    (hm : 0 < m) :
    value n m A c b =
        sInf ((primalObjective n m A c b) '' standardSimplex ℝ (Fin n)) ∧
      sSup ((dualObjective n m A c b) '' standardSimplex ℝ (Fin m)) ≤
        value n m A c b := by
  classical
  constructor
  · have hprimal :
        (fun x =>
            sSup
              ((fun u =>
                    (∑ i, (A x) i * u i) + (∑ i, c i * x i) + (∑ i, b i * u i)) ''
                standardSimplex ℝ (Fin m))) =
          primalObjective n m A c b := by
        funext x
        set r : Fin m → ℝ := fun i => (A x) i + b i
        have hfun :
            (fun u : Fin m → ℝ =>
                (∑ i, (A x) i * u i) + (∑ i, c i * x i) + (∑ i, b i * u i)) =
              fun u => (∑ i, c i * x i) + ∑ i, r i * u i := by
          funext u
          have hsum :
              (∑ i, (A x) i * u i) + (∑ i, b i * u i) = ∑ i, r i * u i := by
            calc
              (∑ i, (A x) i * u i) + (∑ i, b i * u i)
                  = ∑ i, (A x) i * u i + ∑ i, b i * u i := rfl
              _ = ∑ i, ((A x) i * u i + b i * u i) := by
                symm
                simpa using
                  (Finset.sum_add_distrib (s := (Finset.univ : Finset (Fin m)))
                    (f := fun i => (A x) i * u i) (g := fun i => b i * u i))
              _ = ∑ i, ((A x) i + b i) * u i := by
                refine Finset.sum_congr rfl ?_
                intro i hi
                simp [add_mul]
              _ = ∑ i, r i * u i := by simp [r]
          calc
            (∑ i, (A x) i * u i) + (∑ i, c i * x i) + (∑ i, b i * u i)
                = (∑ i, c i * x i) + ((∑ i, (A x) i * u i) + (∑ i, b i * u i)) := by ring
            _ = (∑ i, c i * x i) + ∑ i, r i * u i := by simp [hsum]
        have hconst :
            sSup ((fun u => (∑ i, c i * x i) + ∑ i, r i * u i) '' standardSimplex ℝ (Fin m)) =
              (∑ i, c i * x i) + sSup ((fun u => ∑ i, r i * u i) '' standardSimplex ℝ (Fin m)) := by
          set s : Set ℝ := ((fun u : Fin m → ℝ => ∑ i, r i * u i) '' standardSimplex ℝ (Fin m))
          have hs : BddAbove s := by
            refine ⟨sSup ((fun i : Fin m => r i) '' (Set.univ : Set (Fin m))), ?_⟩
            intro y hy
            rcases hy with ⟨u, hu, rfl⟩
            simpa [Set.image_univ] using (weighted_sum_le_sSup_range (r := r) u hu)
          have hS_nonempty : s.Nonempty := by
            rcases stdSimplex_nonempty_of_pos (n := m) hm with ⟨u, hu⟩
            exact ⟨_, ⟨u, hu, rfl⟩⟩
          simpa [s, Set.image_image, Function.comp_def] using
            (((OrderIso.addLeft (∑ i, c i * x i)).map_csSup' hS_nonempty hs).symm)
        have hsup :
            sSup ((fun u : Fin m → ℝ => ∑ i, r i * u i) '' standardSimplex ℝ (Fin m)) =
              sSup ((fun i : Fin m => r i) '' (Set.univ : Set (Fin m))) := by
          simpa [Set.image_univ] using (sSup_stdSimplex_weighted_sum (r := r))
        calc
          sSup
              ((fun u =>
                    (∑ i, (A x) i * u i) + (∑ i, c i * x i) + (∑ i, b i * u i)) ''
                standardSimplex ℝ (Fin m))
              =
              sSup ((fun u => (∑ i, c i * x i) + ∑ i, r i * u i) '' standardSimplex ℝ (Fin m)) := by
                simp [hfun]
          _ =
              (∑ i, c i * x i) + sSup ((fun u : Fin m → ℝ => ∑ i, r i * u i) '' standardSimplex ℝ (Fin m)) :=
                hconst
          _ =
              (∑ i, c i * x i) + sSup ((fun i : Fin m => r i) '' (Set.univ : Set (Fin m))) :=
                by simp [hsup]
          _ = primalObjective n m A c b x := by
                simp [primalObjective, r]
    simp [value, hprimal]
  ·
    have hne : (standardSimplex ℝ (Fin n)).Nonempty := stdSimplex_nonempty_of_pos hn
    simpa using
      (sSup_dualObjective_le_value (n := n) (m := m) (A := A) (c := c) (b := b) hm hne)

end SimplexMatrixGame

end
