/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Optimization.Constraints.IndexedFeasibleSet
public import ReasLib.Optimization.EqualityConstrained.FletcherPenalty
public import ReasLib.Order.Minimizer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Smooth exact penalties from quadratic subproblems

At each base point, a regularized quadratic model minimizes the linearized
objective plus a squared step norm subject to the linearized constraints.
The module records primal and dual feasibility, stationarity, and
complementarity for this subproblem. Under positive regularization and the
stated derivative hypotheses, a subproblem multiplier also minimizes the
dual quadratic objective over the dual feasible set.

A pointwise choice of these multipliers defines the penalty
`f(x) - π(x)ᵀ c(x)`.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Section 10.5.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ReasLib.Optimization.SmoothExactPenalty

variable {n m : ℕ}

/-- The matrix whose `i`th column is the chosen gradient vector `gradConstraint i x`. -/
def constraintGradientMatrix
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin m) ℝ :=
  fun j i ↦ gradConstraint i x j

/-- The column family of a matrix field, viewed in the ambient Euclidean point space. -/
abbrev matrixColumnFamily
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) :
    Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  fun i x ↦ WithLp.toLp 2 ((A x).col i)

/-- The quadratic objective at a base point `x` is
`d ↦ g(x)ᵀ d + (σ / 2) * ‖d‖²`. -/
def subproblemObjective
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (σ : ℝ) (x d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  dotProduct (g x) d + (σ / 2) * ‖d‖ ^ (2 : ℕ)

/-- The quadratic objective evaluates to the sum of the linear pairing with `g x`
and `σ / 2` times the squared norm of the direction. -/
theorem subproblemObjective_apply
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (σ : ℝ) (x d : EuclideanSpace ℝ (Fin n)) :
    subproblemObjective g σ x d =
      dotProduct (g x) d + (σ / 2) * ‖d‖ ^ (2 : ℕ) := rfl

/-- The half squared-norm gap between two
Euclidean vectors splits into a bilinear term plus the squared norm of their difference. -/
private theorem halfNormSq_gap_eq
    (u v : EuclideanSpace ℝ (Fin n)) :
    (1 / 2 : ℝ) * ‖u‖ ^ (2 : ℕ) - (1 / 2 : ℝ) * ‖v‖ ^ (2 : ℕ) =
      dotProduct v (u - v) + (1 / 2 : ℝ) * ‖u - v‖ ^ (2 : ℕ) := by
  -- Expand the squared norms coordinatewise.
  calc
    (1 / 2 : ℝ) * ‖u‖ ^ (2 : ℕ) - (1 / 2 : ℝ) * ‖v‖ ^ (2 : ℕ)
        = ∑ i, ((1 / 2 : ℝ) * (u i) ^ (2 : ℕ) - (1 / 2 : ℝ) * (v i) ^ (2 : ℕ)) := by
            rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
              Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    _ = ∑ i, (v i * (u i - v i) + (1 / 2 : ℝ) * ((u - v) i) ^ (2 : ℕ)) := by
          -- Normalize each coordinate contribution with scalar arithmetic.
          refine Finset.sum_congr rfl ?_
          intro i hi
          simp
          ring
    _ = dotProduct v (u - v) + (1 / 2 : ℝ) * ‖u - v‖ ^ (2 : ℕ) := by
          -- Fold the coordinate sums back into the dot product and Euclidean norm.
          rw [dotProduct, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum,
            ← Finset.sum_add_distrib]
          simp

/-- The equality-subproblem objective gap from
`d` to `y` splits into the affine stationarity term and a quadratic remainder. -/
theorem subproblemObjective_gap_eq
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (σ : ℝ) (x d y : EuclideanSpace ℝ (Fin n)) :
    subproblemObjective g σ x y -
      subproblemObjective g σ x d =
      dotProduct (g x + σ • d) (y - d) +
        (σ / 2) * ‖y - d‖ ^ (2 : ℕ) := by
  have hsmul : σ * dotProduct d (y - d) = dotProduct (σ • d) (y - d) := by
    simpa [smul_eq_mul] using (smul_dotProduct σ d (y - d)).symm
  -- Split the objective gap into its linear part and the shared half-norm-square gap.
  calc
    subproblemObjective g σ x y -
        subproblemObjective g σ x d
      = dotProduct (g x) (y - d) +
          ((σ / 2) * ‖y‖ ^ (2 : ℕ) - (σ / 2) * ‖d‖ ^ (2 : ℕ)) := by
            rw [subproblemObjective_apply,
              subproblemObjective_apply, add_sub_add_comm,
              dotProduct_sub]
    _ = dotProduct (g x) (y - d) +
          σ * ((1 / 2 : ℝ) * ‖y‖ ^ (2 : ℕ) - (1 / 2 : ℝ) * ‖d‖ ^ (2 : ℕ)) := by
            ring
    _ = dotProduct (g x) (y - d) +
          σ * (dotProduct d (y - d) + (1 / 2 : ℝ) * ‖y - d‖ ^ (2 : ℕ)) := by
            rw [halfNormSq_gap_eq y d]
    _ = dotProduct (g x) (y - d) +
          (dotProduct (σ • d) (y - d) + (σ / 2) * ‖y - d‖ ^ (2 : ℕ)) := by
            rw [mul_add, hsmul]
            ring
    _ = (dotProduct (g x) (y - d) + dotProduct (σ • d) (y - d)) +
          (σ / 2) * ‖y - d‖ ^ (2 : ℕ) := by
            rw [add_assoc]
    _ = dotProduct (g x + σ • d) (y - d) +
          (σ / 2) * ‖y - d‖ ^ (2 : ℕ) := by
            rw [← add_dotProduct]
            simp

/-- The linearized feasible directions have zero affine residuals on the equality indices `E`
and nonnegative affine residuals on the inequality indices `I`. -/
def subproblemFeasibleSet
    (E I : Set (Fin m))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  Constraints.indexedFeasibleSet E I (fun i d ↦ c x i + dotProduct d (gradConstraint i x))

/-- Membership in the subproblem feasible set is equivalent to zero affine residuals on `E`
and nonnegative affine residuals on `I`. -/
theorem mem_subproblemFeasibleSet_iff
    (E I : Set (Fin m))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x d : EuclideanSpace ℝ (Fin n)) :
    d ∈ subproblemFeasibleSet E I c gradConstraint x ↔
      (∀ i ∈ E, c x i + dotProduct d (gradConstraint i x) = 0) ∧
        ∀ i ∈ I, 0 ≤ c x i + dotProduct d (gradConstraint i x) := Iff.rfl

/-- Dual-feasible multiplier vectors have nonnegative coordinates on the inequality index set `I`. -/
def dualFeasibleSet
    (I : Set (Fin m)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {π | ∀ i ∈ I, 0 ≤ π i}

/-- Membership in `dualFeasibleSet I` is exactly the side
condition `π_i ≥ 0` for `i ∈ I`. -/
theorem mem_dualFeasibleSet_iff
    (I : Set (Fin m))
    (π : EuclideanSpace ℝ (Fin m)) :
    π ∈ dualFeasibleSet I ↔ ∀ i ∈ I, 0 ≤ π i := Iff.rfl

/-- `SubproblemStationarity g gradConstraint σ x π d` is the
stationarity equation `g(x) + σ d = ∑ i, π_i ∇ c_i(x)`. -/
def SubproblemStationarity
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin m)) (d : EuclideanSpace ℝ (Fin n)) : Prop :=
  g x + σ • d = ∑ i : Fin m, π i • gradConstraint i x

/-- Unfolding `SubproblemStationarity g gradConstraint σ x π d` gives
the stationarity equation. -/
theorem subproblemStationarity_iff
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin m)) (d : EuclideanSpace ℝ (Fin n)) :
    SubproblemStationarity g gradConstraint σ x π d ↔
      g x + σ • d = ∑ i : Fin m, π i • gradConstraint i x := Iff.rfl

/-- `SubproblemComplementarity I c gradConstraint x π d` is the
complementarity condition for the inequality constraints. -/
def SubproblemComplementarity
    (I : Set (Fin m))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin m)) (d : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i ∈ I, π i * (c x i + dotProduct d (gradConstraint i x)) = 0

/-- Unfolding
`SubproblemComplementarity I c gradConstraint x π d` gives the
complementarity equations. -/
theorem subproblemComplementarity_iff
    (I : Set (Fin m))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin m)) (d : EuclideanSpace ℝ (Fin n)) :
    SubproblemComplementarity I c gradConstraint x π d ↔
      ∀ i ∈ I, π i * (c x i + dotProduct d (gradConstraint i x)) = 0 := Iff.rfl

/-- `SubproblemFirstOrderConditions I g c gradConstraint σ x π d`
collects the stationarity and complementarity conditions. -/
def SubproblemFirstOrderConditions
    (I : Set (Fin m))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin m)) (d : EuclideanSpace ℝ (Fin n)) : Prop :=
  SubproblemStationarity g gradConstraint σ x π d ∧
    SubproblemComplementarity I c gradConstraint x π d

/-- Unfolding `SubproblemFirstOrderConditions` gives the
stationarity and complementarity conditions. -/
theorem subproblemFirstOrderConditions_iff
    (I : Set (Fin m))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin m)) (d : EuclideanSpace ℝ (Fin n)) :
    SubproblemFirstOrderConditions
        I g c gradConstraint σ x π d ↔
      SubproblemStationarity g gradConstraint σ x π d ∧
        SubproblemComplementarity I c gradConstraint x π d := Iff.rfl

/-- `SubproblemKKT I g c gradConstraint σ x π d` collects the
dual-feasibility and first-order conditions for the linearized subproblem. -/
def SubproblemKKT
    (I : Set (Fin m))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin m)) (d : EuclideanSpace ℝ (Fin n)) : Prop :=
  π ∈ dualFeasibleSet I ∧
    SubproblemFirstOrderConditions
      I g c gradConstraint σ x π d

/-- Unfolding `SubproblemKKT` gives the dual-feasibility,
stationarity, and complementarity conditions. -/
theorem subproblemKKT_iff
    (I : Set (Fin m))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin m)) (d : EuclideanSpace ℝ (Fin n)) :
    SubproblemKKT
        I g c gradConstraint σ x π d ↔
      π ∈ dualFeasibleSet I ∧
        SubproblemFirstOrderConditions
          I g c gradConstraint σ x π d := Iff.rfl

/-- A multiplier for the linearized subproblem at `x` has a feasible minimizing direction
satisfying the KKT conditions. The sets `E` and `I` partition the constraint indices. -/
structure IsSubproblemMultiplier
    (E I : Set (Fin m))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin m))
    (hcover : E ∪ I = Set.univ) (hdisj : Disjoint E I) : Prop where
  exists_direction :
    ∃ d : EuclideanSpace ℝ (Fin n),
      d ∈ subproblemFeasibleSet E I c gradConstraint x ∧
        IsMinOn (subproblemObjective g σ x)
          (subproblemFeasibleSet E I c gradConstraint x) d ∧
        SubproblemKKT I g c gradConstraint σ x π d

/-- Build a general smooth exact penalty multiplier witness from an explicit minimizing direction
and its KKT conditions. -/
def IsSubproblemMultiplier.ofDirection
    (E I : Set (Fin m))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin m))
    (hcover : E ∪ I = Set.univ) (hdisj : Disjoint E I)
    (d : EuclideanSpace ℝ (Fin n))
    (hdFeasible : d ∈ subproblemFeasibleSet E I c gradConstraint x)
    (hdmin : IsMinOn (subproblemObjective g σ x)
      (subproblemFeasibleSet E I c gradConstraint x) d)
    (hkkt : SubproblemKKT I g c gradConstraint σ x π d) :
    IsSubproblemMultiplier
      E I g c gradConstraint σ x π hcover hdisj :=
  ⟨⟨d, hdFeasible, hdmin, hkkt⟩⟩

/-- Unfolding `IsSubproblemMultiplier` gives a minimizing direction
together with the dual-feasibility, stationarity, and complementarity conditions. -/
theorem isSubproblemMultiplier_iff
    (E I : Set (Fin m))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ)
    (hcover : E ∪ I = Set.univ) (hdisj : Disjoint E I)
    (x : EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin m)) :
    IsSubproblemMultiplier
        E I g c gradConstraint σ x π hcover hdisj ↔
      ∃ d : EuclideanSpace ℝ (Fin n),
        d ∈ subproblemFeasibleSet E I c gradConstraint x ∧
          IsMinOn (subproblemObjective g σ x)
            (subproblemFeasibleSet E I c gradConstraint x) d ∧
          SubproblemKKT I g c gradConstraint σ x π d := by
  constructor
  · intro h
    exact h.exists_direction
  · rintro ⟨d, hdFeasible, hdmin, hkkt⟩
    exact ⟨⟨d, hdFeasible, hdmin, hkkt⟩⟩

/-- For a matrix field `A`, the general stationarity equation specialized to the column family
`i ↦ A(·)_{· i}` recovers the equality-constrained matrix equation `g(x) + σ d = A(x) π`. -/
theorem subproblemStationarity_iff_matrix
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (σ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin m)) (d : EuclideanSpace ℝ (Fin n)) :
    SubproblemStationarity
        g (matrixColumnFamily A) σ x π d ↔
      g x + σ • d = Matrix.toEuclideanLin (A x) π := by
  constructor <;> intro h <;> ext j
  · have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) h
    simpa [SubproblemStationarity, matrixColumnFamily, Matrix.col,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, mul_comm] using hcoord
  · have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v j) h
    simpa [SubproblemStationarity, matrixColumnFamily, Matrix.col,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
      dotProduct, mul_comm] using hcoord

/-- A multiplier field selects a linearized subproblem multiplier at each base point, for an
equality and inequality index partition `E`, `I`. -/
def IsMultiplierField
    (E I : Set (Fin m))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ)
    (hcover : E ∪ I = Set.univ) (hdisj : Disjoint E I)
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin n),
    IsSubproblemMultiplier
      E I g c gradConstraint σ x (π x) hcover hdisj

/-- Unfolding `IsMultiplierField` gives the pointwise requirement that
`π x` be a multiplier of the linearized subproblem at every base point `x`. -/
theorem isMultiplierField_iff
    (E I : Set (Fin m))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ)
    (hcover : E ∪ I = Set.univ) (hdisj : Disjoint E I)
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsMultiplierField
        E I g c gradConstraint σ hcover hdisj π ↔
      ∀ x : EuclideanSpace ℝ (Fin n),
        IsSubproblemMultiplier
          E I g c gradConstraint σ x (π x) hcover hdisj := Iff.rfl

/-- For a field `π` certified to select a subproblem multiplier at each point of the
equality and inequality constrained problem, the penalty is `f x − π(x)ᵀ c(x)`.
It is the diagonal penalty with zero weights. -/
def penaltyOfMultiplierField
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (E I : Set (Fin m))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ)
    (hcover : E ∪ I = Set.univ) (hdisj : Disjoint E I)
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hπ : IsMultiplierField E I g c gradConstraint σ hcover hdisj π)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let _ := hπ
  FletcherPenalty.diagonalPenalty f π c (FletcherPenalty.constantWeights 0) x

/-- The penalty from a certified multiplier field evaluates to `f x − π(x)ᵀ c(x)`. -/
theorem penaltyOfMultiplierField_apply
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (E I : Set (Fin m))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ)
    (hcover : E ∪ I = Set.univ) (hdisj : Disjoint E I)
    (π : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (hπ : IsMultiplierField E I g c gradConstraint σ hcover hdisj π)
    (x : EuclideanSpace ℝ (Fin n)) :
    penaltyOfMultiplierField f E I g c gradConstraint σ hcover hdisj π hπ x =
      f x - dotProduct (π x) (c x) := by
  exact FletcherPenalty.diagonalPenalty_zeroWeights_apply f c π x

/-- The dual objective of the linearized subproblem is
`π ↦ (1 / 2) * ‖g(x) − ∑ i, π_i • ∇ c_i(x)‖² + σ * πᵀ c(x)`. -/
def dualObjective
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ‖g x - ∑ i : Fin m, π i • gradConstraint i x‖ ^ (2 : ℕ) +
    σ * dotProduct π (c x)

/-- The dual objective evaluates to the half squared norm of the stationarity residual plus
the multiplier–constraint pairing scaled by `σ`. -/
theorem dualObjective_apply
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin m)) :
    dualObjective g c gradConstraint σ x π =
      (1 / 2 : ℝ) * ‖g x - ∑ i : Fin m, π i • gradConstraint i x‖ ^ (2 : ℕ) +
        σ * dotProduct π (c x) := rfl

/-- The dual objective at `π` is at most its value at every multiplier feasible on the
inequality index set `I`. -/
def IsDualMinOn
    (I : Set (Fin m))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin m)) : Prop :=
  IsMinOn
    (dualObjective g c gradConstraint σ x)
    (dualFeasibleSet I)
    π

/-- The dual comparison predicate is objective minimality on the dual feasible set. -/
theorem isDualMinOn_iff
    (I : Set (Fin m))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin m)) :
    IsDualMinOn
        I g c gradConstraint σ x π ↔
      IsMinOn
        (dualObjective g c gradConstraint σ x)
        (dualFeasibleSet I)
        π := Iff.rfl

/-- The dual residual at `μ` is the dual residual
at `π` minus the gradient combination weighted by `μ - π`. -/
private theorem dualResidual_eq_sub
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (π μ : EuclideanSpace ℝ (Fin m)) :
    g x - ∑ i : Fin m, μ i • gradConstraint i x =
      (g x - ∑ i : Fin m, π i • gradConstraint i x) -
        ∑ i : Fin m, (μ i - π i) • gradConstraint i x := by
  -- Reexpress the `μ`-residual through the `π`-residual and the multiplier difference.
  calc
    g x - ∑ i : Fin m, μ i • gradConstraint i x
        = g x -
            ((∑ i : Fin m, π i • gradConstraint i x) +
              ∑ i : Fin m, (μ i - π i) • gradConstraint i x) := by
              congr 1
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl ?_
              intro i hi
              simp [sub_eq_add_neg, add_smul, add_comm]
    _ = (g x - ∑ i : Fin m, π i • gradConstraint i x) -
          ∑ i : Fin m, (μ i - π i) • gradConstraint i x := by
            simp [sub_eq_add_neg, add_assoc, add_comm]

/-- Under the subproblem stationarity equation,
the dual objective gap from `π` to `μ` splits into a squared norm plus a residual-weighted sum. -/
theorem dualObjective_gap_eq
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (π μ : EuclideanSpace ℝ (Fin m)) (d : EuclideanSpace ℝ (Fin n))
    (hstationary : SubproblemStationarity
      g gradConstraint σ x π d) :
    dualObjective g c gradConstraint σ x μ -
      dualObjective g c gradConstraint σ x π =
      (1 / 2 : ℝ) * ‖∑ i : Fin m, (μ i - π i) • gradConstraint i x‖ ^ (2 : ℕ) +
        σ * ∑ i : Fin m, (μ i - π i) * (c x i + dotProduct d (gradConstraint i x)) := by
  let residualPi : EuclideanSpace ℝ (Fin n) := g x - ∑ i : Fin m, π i • gradConstraint i x
  let residualDiff : EuclideanSpace ℝ (Fin n) := ∑ i : Fin m, (μ i - π i) • gradConstraint i x
  have hstationaryEq :
      g x + σ • d = ∑ i : Fin m, π i • gradConstraint i x :=
    (subproblemStationarity_iff g gradConstraint σ x π d).1 hstationary
  have hresMu :
      g x - ∑ i : Fin m, μ i • gradConstraint i x = residualPi - residualDiff := by
    simpa [residualPi, residualDiff] using
      dualResidual_eq_sub g gradConstraint x π μ
  have hresMuSub :
      (g x - ∑ i : Fin m, μ i • gradConstraint i x) - residualPi = -residualDiff := by
    rw [hresMu]
    simp [sub_eq_add_neg, residualDiff, add_assoc]
  have hresPi : residualPi = -σ • d := by
    -- Stationarity turns the `π`-residual into the negative quadratic-gradient term `-σ d`.
    calc
      residualPi = g x - ∑ i : Fin m, π i • gradConstraint i x := by rfl
      _ = g x - (g x + σ • d) := by rw [hstationaryEq]
      _ = -σ • d := by simp
  have hdotResidualDiff :
      dotProduct d residualDiff =
        ∑ i : Fin m, (μ i - π i) * dotProduct d (gradConstraint i x) := by
    -- Expand the dot product against the multiplier-difference gradient sum one term at a time.
    calc
      dotProduct d residualDiff
          = dotProduct d (∑ i ∈ Finset.univ, (μ i - π i) • gradConstraint i x) := by
              simp [residualDiff]
      _ = ∑ i ∈ Finset.univ, dotProduct d ((μ i - π i) • gradConstraint i x) := by
            rw [dotProduct_sum]
      _ = ∑ i ∈ Finset.univ, (μ i - π i) * dotProduct d (gradConstraint i x) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [dotProduct_smul]
            rfl
      _ = ∑ i : Fin m, (μ i - π i) * dotProduct d (gradConstraint i x) := by simp
  have hbilinearFirst :
      dotProduct residualPi ((g x - ∑ i : Fin m, μ i • gradConstraint i x) - residualPi) =
        dotProduct residualPi (-residualDiff) := by
    simpa using congrArg (fun w : EuclideanSpace ℝ (Fin n) => dotProduct residualPi w) hresMuSub
  have hbilinear :
      dotProduct residualPi ((g x - ∑ i : Fin m, μ i • gradConstraint i x) - residualPi) =
        σ * ∑ i : Fin m, (μ i - π i) * dotProduct d (gradConstraint i x) := by
    -- Replace the `π`-residual by `-σ d` and push the dot product through the finite sum.
    calc
      dotProduct residualPi ((g x - ∑ i : Fin m, μ i • gradConstraint i x) - residualPi)
          = dotProduct residualPi (-residualDiff) := hbilinearFirst
      _ = dotProduct (-σ • d) (-residualDiff) := by rw [hresPi]
      _ = dotProduct (σ • d) residualDiff := by simp
      _ = σ * dotProduct d residualDiff := by
            exact smul_dotProduct σ d residualDiff
      _ = σ * ∑ i : Fin m, (μ i - π i) * dotProduct d (gradConstraint i x) := by
            rw [hdotResidualDiff]
  have hlinearBase :
      dotProduct μ (c x) - dotProduct π (c x) =
        ∑ i : Fin m, (μ i - π i) * c x i := by
    -- The linear part of the dual objective is already the multiplier-difference pairing
    -- with `c x`.
    calc
      dotProduct μ (c x) - dotProduct π (c x)
          = dotProduct (μ - π) (c x) := by
              exact (sub_dotProduct μ π (c x)).symm
      _ = ∑ i : Fin m, (μ i - π i) * c x i := by
            simp [dotProduct]
  have hlinear :
      σ * (dotProduct μ (c x) - dotProduct π (c x)) =
        σ * ∑ i : Fin m, (μ i - π i) * c x i := by
    rw [hlinearBase]
  have hsumCombine :
      σ * ∑ i : Fin m, (μ i - π i) * dotProduct d (gradConstraint i x) +
          σ * ∑ i : Fin m, (μ i - π i) * c x i =
        σ * ∑ i : Fin m, (μ i - π i) * (c x i + dotProduct d (gradConstraint i x)) := by
    -- Merge the two weighted sums before restoring the final residual form.
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine congrArg (fun t : ℝ => σ * t) ?_
    refine Finset.sum_congr rfl ?_
    intro i hi
    ring
  -- Apply the shared quadratic-gap lemma to the two residual vectors and then rewrite the
  -- bilinear and linear terms into the residual-weighted sum.
  calc
    dualObjective g c gradConstraint σ x μ -
        dualObjective g c gradConstraint σ x π
      = ((1 / 2 : ℝ) * ‖g x - ∑ i : Fin m, μ i • gradConstraint i x‖ ^ (2 : ℕ) -
            (1 / 2 : ℝ) * ‖g x - ∑ i : Fin m, π i • gradConstraint i x‖ ^ (2 : ℕ)) +
          σ * (dotProduct μ (c x) - dotProduct π (c x)) := by
            rw [dualObjective_apply,
              dualObjective_apply]
            ring
    _ = dotProduct residualPi ((g x - ∑ i : Fin m, μ i • gradConstraint i x) - residualPi) +
          (1 / 2 : ℝ) * ‖(g x - ∑ i : Fin m, μ i • gradConstraint i x) - residualPi‖ ^ (2 : ℕ) +
          σ * (dotProduct μ (c x) - dotProduct π (c x)) := by
            simpa [residualPi] using congrArg
              (fun t : ℝ ↦ t + σ * (dotProduct μ (c x) - dotProduct π (c x)))
              (halfNormSq_gap_eq (g x - ∑ i : Fin m, μ i • gradConstraint i x) residualPi)
    _ = σ * ∑ i : Fin m, (μ i - π i) * dotProduct d (gradConstraint i x) +
          (1 / 2 : ℝ) * ‖residualDiff‖ ^ (2 : ℕ) +
          σ * ∑ i : Fin m, (μ i - π i) * c x i := by
            rw [hbilinear, hlinear, hresMuSub]
            simp [norm_neg]
    _ = (1 / 2 : ℝ) * ‖residualDiff‖ ^ (2 : ℕ) +
          (σ * ∑ i : Fin m, (μ i - π i) * dotProduct d (gradConstraint i x) +
            σ * ∑ i : Fin m, (μ i - π i) * c x i) := by
            ring
    _ = (1 / 2 : ℝ) * ‖residualDiff‖ ^ (2 : ℕ) +
          σ * ∑ i : Fin m, (μ i - π i) * (c x i + dotProduct d (gradConstraint i x)) := by
            rw [hsumCombine]
    _ = (1 / 2 : ℝ) * ‖∑ i : Fin m, (μ i - π i) • gradConstraint i x‖ ^ (2 : ℕ) +
          σ * ∑ i : Fin m, (μ i - π i) * (c x i + dotProduct d (gradConstraint i x)) := by
            rfl

/-- Feasibility and complementarity force the
residual-weighted sum in the dual gap identity to be nonnegative. -/
private theorem residualWeightedSum_nonneg
    (E I : Set (Fin m))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (π μ : EuclideanSpace ℝ (Fin m)) (d : EuclideanSpace ℝ (Fin n))
    (hcover : E ∪ I = Set.univ)
    (hdFeasible : d ∈ subproblemFeasibleSet E I c gradConstraint x)
    (hμ : μ ∈ dualFeasibleSet I)
    (hcomp : SubproblemComplementarity I c gradConstraint x π d) :
    0 ≤ ∑ i : Fin m, (μ i - π i) * (c x i + dotProduct d (gradConstraint i x)) := by
  have hdEqIneq :=
    (mem_subproblemFeasibleSet_iff E I c gradConstraint x d).1 hdFeasible
  have hμNonneg := (mem_dualFeasibleSet_iff I μ).1 hμ
  have hcompEq := (subproblemComplementarity_iff
    I c gradConstraint x π d).1 hcomp
  refine Finset.sum_nonneg ?_
  intro i hi
  have hcoveri : i ∈ E ∨ i ∈ I := by
    have hmem : i ∈ E ∪ I := by
      rw [hcover]
      simp
    rw [Set.mem_union] at hmem
    exact hmem
  rcases hcoveri with hEi | hIi
  · -- Equality-index residuals vanish by primal feasibility.
    have hresEq : c x i + dotProduct d (gradConstraint i x) = 0 := hdEqIneq.1 i hEi
    simp [hresEq]
  · -- Inequality-index residuals survive with coefficient `μ i`, since complementarity kills
    -- the `π i` contribution and dual feasibility supplies `μ i ≥ 0`.
    have hresNonneg : 0 ≤ c x i + dotProduct d (gradConstraint i x) := hdEqIneq.2 i hIi
    have hterm :
        (μ i - π i) * (c x i + dotProduct d (gradConstraint i x)) =
          μ i * (c x i + dotProduct d (gradConstraint i x)) := by
      calc
        (μ i - π i) * (c x i + dotProduct d (gradConstraint i x))
            = μ i * (c x i + dotProduct d (gradConstraint i x)) -
                π i * (c x i + dotProduct d (gradConstraint i x)) := by
                  ring
        _ = μ i * (c x i + dotProduct d (gradConstraint i x)) := by
              rw [hcompEq i hIi]
              ring
    rw [hterm]
    exact mul_nonneg (hμNonneg i hIi) hresNonneg

/-- With positive `σ`, a partition of the constraint indices, and a gradient family representing
the derivative at `x`, a linearized subproblem multiplier compares below every dual-feasible
multiplier in the dual objective. -/
theorem isDualMinOn_of_subproblemMultiplier
    (E I : Set (Fin m))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin m))
    (hσ : 0 < σ)
    (hcover : E ∪ I = Set.univ)
    (hdisj : Disjoint E I)
    (hgrad : HasFDerivAt c
      ((Matrix.toEuclideanLin
        ((constraintGradientMatrix gradConstraint x).transpose)).toContinuousLinearMap)
      x)
    (hπ : IsSubproblemMultiplier
      E I g c gradConstraint σ x π hcover hdisj) :
    IsDualMinOn
      I g c gradConstraint σ x π := by
  let _ := hgrad
  rcases hπ.exists_direction with ⟨d, hdFeasible, _, hkkt⟩
  rcases (subproblemKKT_iff I g c gradConstraint σ x π d).1 hkkt with
    ⟨hπFeasible, hfirst⟩
  rcases
      (subproblemFirstOrderConditions_iff
        I g c gradConstraint σ x π d).1 hfirst with
    ⟨hstationary, hcomp⟩
  rw [isDualMinOn_iff, isMinOn_iff]
  intro μ hμ
  have hgap :
      dualObjective g c gradConstraint σ x μ -
        dualObjective g c gradConstraint σ x π =
        (1 / 2 : ℝ) * ‖∑ i : Fin m, (μ i - π i) • gradConstraint i x‖ ^ (2 : ℕ) +
          σ * ∑ i : Fin m, (μ i - π i) * (c x i + dotProduct d (gradConstraint i x)) :=
    dualObjective_gap_eq
      g c gradConstraint σ x π μ d hstationary
  have hnorm_nonneg :
      0 ≤ ‖∑ i : Fin m, (μ i - π i) • gradConstraint i x‖ ^ (2 : ℕ) := by
    simpa [pow_two] using
      sq_nonneg ‖∑ i : Fin m, (μ i - π i) • gradConstraint i x‖
  have hsq_nonneg :
      0 ≤ (1 / 2 : ℝ) * ‖∑ i : Fin m, (μ i - π i) • gradConstraint i x‖ ^ (2 : ℕ) := by
    exact mul_nonneg (by norm_num) hnorm_nonneg
  have hresidual_nonneg :
      0 ≤ ∑ i : Fin m, (μ i - π i) * (c x i + dotProduct d (gradConstraint i x)) :=
    residualWeightedSum_nonneg E I c gradConstraint x π μ d hcover hdFeasible hμ hcomp
  have hweighted_nonneg :
      0 ≤ σ * ∑ i : Fin m, (μ i - π i) * (c x i + dotProduct d (gradConstraint i x)) := by
    exact mul_nonneg hσ.le hresidual_nonneg
  have hdiff_nonneg :
      0 ≤ dualObjective g c gradConstraint σ x μ -
        dualObjective g c gradConstraint σ x π := by
    rw [hgap]
    exact add_nonneg hsq_nonneg hweighted_nonneg
  linarith

/-- With positive `σ` and the specified derivative, a subproblem multiplier is dual-feasible
and minimizes the dual objective over the dual feasible set. -/
theorem mem_dualSolutions_of_subproblemMultiplier
    (E I : Set (Fin m))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (gradConstraint : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin m))
    (hσ : 0 < σ)
    (hcover : E ∪ I = Set.univ)
    (hdisj : Disjoint E I)
    (hgrad : HasFDerivAt c
      ((Matrix.toEuclideanLin
        ((constraintGradientMatrix gradConstraint x).transpose)).toContinuousLinearMap)
      x)
    (hπ : IsSubproblemMultiplier
      E I g c gradConstraint σ x π hcover hdisj) :
    π ∈ constrained_problem_solutions
      (dualObjective g c gradConstraint σ x)
      (dualFeasibleSet I) := by
  rcases hπ.exists_direction with ⟨d, _, _, hkkt⟩
  exact mem_constrained_problem_solutions_iff.mpr
    ⟨(subproblemKKT_iff I g c gradConstraint σ x π d).mp hkkt |>.1,
      isDualMinOn_of_subproblemMultiplier
        E I g c gradConstraint σ x π hσ hcover hdisj hgrad hπ⟩

end ReasLib.Optimization.SmoothExactPenalty
