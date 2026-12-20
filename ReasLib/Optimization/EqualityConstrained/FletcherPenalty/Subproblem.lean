/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.LinearAlgebra.Matrix.Pseudoinverse
public import ReasLib.Optimization.Constraints.SmoothExactPenalty
import Mathlib.Tactic.Linarith

/-!
# The equality subproblem for Fletcher's smooth penalty

The quadratic direction subproblem imposes the linearized equality
`A(x)ᵀd + c(x) = 0`. For positive quadratic weight, feasibility and
stationarity suffice for optimality. A Moore–Penrose inverse gives an
explicit residual-corrected multiplier for the feasible subproblem.
That multiplier defines the smooth penalty `f(x) - π(x)ᵀc(x)`. The
feasible-set and multiplier predicates agree with the general smooth
exact penalty construction specialized to equality constraints.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear
  Programming* (2006), Chapter 10.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ReasLib.Optimization.FletcherPenalty

variable {n m : ℕ}

/-- The equality-constrained penalty correction is the matrix
`(2 * σ) • (Aplus x * (Aplus x)ᵀ)`. -/
def correction
    (Aplus : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin m) (Fin m) ℝ :=
  (2 * σ) • (Aplus x * (Aplus x).transpose)

/-- The equality penalty correction evaluates to twice `σ` times the product of the supplied
pseudoinverse matrix and its transpose. -/
theorem correction_apply
    (Aplus : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    correction Aplus σ x =
      (2 * σ) • (Aplus x * (Aplus x).transpose) := rfl

/-- The equality subproblem multiplier applies `Aplus x` to the field value `g x` corrected
by the residual term `σ • (Aplus x)ᵀ c(x)`. -/
def subproblemMultiplier
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Aplus : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  Matrix.toEuclideanLin (Aplus x)
    (g x - σ • Matrix.toEuclideanLin ((Aplus x).transpose) (c x))

/-- The explicit multiplier at `x` is `Aplus x` applied to `g x − σ • (Aplus x)ᵀ c(x)`. -/
theorem subproblemMultiplier_apply
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Aplus : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    subproblemMultiplier g c Aplus σ x =
      Matrix.toEuclideanLin (Aplus x)
        (g x - σ • Matrix.toEuclideanLin ((Aplus x).transpose) (c x)) := rfl

/-- The equality-constrained smooth exact penalty is `f x − π(x)ᵀ c(x)`, where `π` is the
explicit corrected multiplier and the diagonal penalty weights are zero. -/
def penaltyOfSubproblemMultiplier
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Aplus : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  diagonalPenalty
    f (subproblemMultiplier g c Aplus σ) c (constantWeights 0) x

/-- The equality-constrained penalty evaluates to `f x` minus the pairing of the explicit
corrected multiplier with `c x`. -/
theorem penaltyOfSubproblemMultiplier_apply
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (Aplus : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ) (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    penaltyOfSubproblemMultiplier f g c Aplus σ x =
      f x - dotProduct (subproblemMultiplier g c Aplus σ x) (c x) := by
  exact diagonalPenalty_zeroWeights_apply f c
    (subproblemMultiplier g c Aplus σ) x

/-- The feasible set of the equality-constrained quadratic subproblem
`A(x)ᵀ d + c(x) = 0`. -/
def subproblemFeasibleSet
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {d | Matrix.toEuclideanLin ((A x).transpose) d + c x = 0}

/-- Membership in `subproblemFeasibleSet A c x` is exactly the linearized
equality constraint `A(x)ᵀ d + c(x) = 0`. -/
theorem mem_subproblemFeasibleSet_iff
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x d : EuclideanSpace ℝ (Fin n)) :
    d ∈ subproblemFeasibleSet A c x ↔
      Matrix.toEuclideanLin ((A x).transpose) d + c x = 0 := Iff.rfl

/-- An equality subproblem multiplier `π` has a feasible minimizing direction `d`
satisfying `g(x) + σ d = A(x) π`. -/
def IsSubproblemMultiplier
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ d : EuclideanSpace ℝ (Fin n),
    d ∈ subproblemFeasibleSet A c x ∧
      IsMinOn (SmoothExactPenalty.subproblemObjective g σ x)
        (subproblemFeasibleSet A c x) d ∧
      g x + σ • d = Matrix.toEuclideanLin (A x) π

/-- Unfolding `IsSubproblemMultiplier A g c σ x π` gives the
existence of a minimizing direction `d` together with the stationarity equation
`g(x) + σ d = A(x) π`. -/
theorem isSubproblemMultiplier_iff
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin m)) :
    IsSubproblemMultiplier A g c σ x π ↔
      ∃ d : EuclideanSpace ℝ (Fin n),
        d ∈ subproblemFeasibleSet A c x ∧
          IsMinOn (SmoothExactPenalty.subproblemObjective g σ x)
            (subproblemFeasibleSet A c x) d ∧
          g x + σ • d = Matrix.toEuclideanLin (A x) π := Iff.rfl

/-- Matrix multiplication inside
`Matrix.toEuclideanLin` evaluates as composition of the two matrix actions. -/
private theorem toEuclideanLin_mul_apply
    {l m n : ℕ}
    (M : Matrix (Fin l) (Fin m) ℝ) (N : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (M * N) v =
      Matrix.toEuclideanLin M (Matrix.toEuclideanLin N v) := by
  simpa only [Matrix.toEuclideanLin, LinearMap.comp_apply] using
    congrArg (fun f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin l) ↦ f v)
      (Matrix.toLpLin_mul_same 2 M N)

/-- Pairing `Matrix.toEuclideanLin A u` with `v`
transfers the matrix action to the transpose. -/
private theorem dotProduct_toEuclideanLin_eq_transpose
    (A : Matrix (Fin n) (Fin m) ℝ) (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    dotProduct (Matrix.toEuclideanLin A u) v =
      dotProduct u (Matrix.toEuclideanLin A.transpose v) := by
  change dotProduct (A.mulVec u.ofLp) v.ofLp =
    dotProduct u.ofLp (A.transpose.mulVec v.ofLp)
  rw [dotProduct_comm (A.mulVec u.ofLp)]
  exact (Matrix.dotProduct_transpose_mulVec A u.ofLp v.ofLp).symm

/-- Feasibility supplies that `c x` lies in the
row space of `A x`, so the row projector `Aplus x * A x` fixes `c x`. -/
private theorem rowProjector_apply_constraint_eq
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (Aplus : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n))
    (hAplus : Matrix.IsMoorePenroseInverse (Aplus x) (A x))
    {d0 : EuclideanSpace ℝ (Fin n)}
    (hd0 : d0 ∈ subproblemFeasibleSet A c x) :
    Matrix.toEuclideanLin (Aplus x * A x) (c x) = c x := by
  have hconstraint :
      Matrix.toEuclideanLin ((A x).transpose) d0 = - c x := by
    rw [eq_neg_iff_add_eq_zero]
    simpa [add_comm] using
      (mem_subproblemFeasibleSet_iff A c x d0).1 hd0
  -- Rewrite `c x` through a feasible witness and then collapse the row projector on the row space.
  calc
    Matrix.toEuclideanLin (Aplus x * A x) (c x)
        = Matrix.toEuclideanLin (Aplus x * A x)
            (-Matrix.toEuclideanLin ((A x).transpose) d0) := by
              congr 1
              simp [hconstraint]
    _ = -Matrix.toEuclideanLin (Aplus x * A x)
          (Matrix.toEuclideanLin ((A x).transpose) d0) := by
            simp
    _ = -Matrix.toEuclideanLin ((Aplus x * A x) * (A x).transpose) d0 := by
          rw [← toEuclideanLin_mul_apply]
    _ = -Matrix.toEuclideanLin ((A x).transpose) d0 := by
          rw [hAplus.rowProjector_mul_transpose_eq]
    _ = c x := by
          rw [hconstraint]
          simp

/-- Feasible directions differ by an element of
the kernel of `A(x)ᵀ`. -/
private theorem equalityFeasibleDiff_transpose_apply_eq_zero
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n))
    {d y : EuclideanSpace ℝ (Fin n)}
    (hd : d ∈ subproblemFeasibleSet A c x)
    (hy : y ∈ subproblemFeasibleSet A c x) :
    Matrix.toEuclideanLin ((A x).transpose) (y - d) = 0 := by
  -- Rewrite both feasible points against the same affine constraint right-hand side.
  have hdEq : Matrix.toEuclideanLin ((A x).transpose) d = -c x := by
    rw [eq_neg_iff_add_eq_zero]
    simpa [add_comm] using (mem_subproblemFeasibleSet_iff A c x d).1 hd
  have hyEq : Matrix.toEuclideanLin ((A x).transpose) y = -c x := by
    rw [eq_neg_iff_add_eq_zero]
    simpa [add_comm] using (mem_subproblemFeasibleSet_iff A c x y).1 hy
  -- Subtract the two affine equations to place the feasible difference in the homogeneous kernel.
  calc
    Matrix.toEuclideanLin ((A x).transpose) (y - d)
        = Matrix.toEuclideanLin ((A x).transpose) y -
            Matrix.toEuclideanLin ((A x).transpose) d := by
              simp
    _ = (-c x) - (-c x) := by rw [hyEq, hdEq]
    _ = 0 := by simp

/-- For positive `σ`, a feasible direction satisfying `g(x) + σ d = A(x) π` minimizes
the quadratic objective on the affine equality feasible set. -/
theorem isMinOn_of_subproblemStationary
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin m)) (d : EuclideanSpace ℝ (Fin n))
    (hσ : 0 < σ)
    (hd : d ∈ subproblemFeasibleSet A c x)
    (hstationary : g x + σ • d = Matrix.toEuclideanLin (A x) π) :
    IsMinOn (SmoothExactPenalty.subproblemObjective g σ x)
      (subproblemFeasibleSet A c x) d := by
  rw [isMinOn_iff]
  intro y hy
  have htransposeZero :
      Matrix.toEuclideanLin ((A x).transpose) (y - d) = 0 :=
    equalityFeasibleDiff_transpose_apply_eq_zero A c x hd hy
  have hlinear :
      dotProduct (g x + σ • d) (y - d) = 0 := by
    -- Pair stationarity with the feasible difference and move the matrix action to `A(x)ᵀ`.
    calc
      dotProduct (g x + σ • d) (y - d)
          = dotProduct (Matrix.toEuclideanLin (A x) π) (y - d) := by rw [hstationary]
      _ = dotProduct π (Matrix.toEuclideanLin ((A x).transpose) (y - d)) := by
            simpa using dotProduct_toEuclideanLin_eq_transpose (A x) π (y - d)
      _ = 0 := by simp [htransposeZero]
  have hnorm_nonneg : 0 ≤ ‖y - d‖ ^ (2 : ℕ) := by
    simpa [pow_two] using sq_nonneg ‖y - d‖
  have hquad_nonneg : 0 ≤ (σ / 2) * ‖y - d‖ ^ (2 : ℕ) := by
    have hsigmaHalf : 0 ≤ σ / 2 := by linarith
    exact mul_nonneg hsigmaHalf hnorm_nonneg
  have hgap_nonneg :
      0 ≤ SmoothExactPenalty.subproblemObjective g σ x y -
        SmoothExactPenalty.subproblemObjective g σ x d := by
    -- After the stationarity term vanishes, only the nonnegative quadratic remainder remains.
    rw [SmoothExactPenalty.subproblemObjective_gap_eq g σ x d y, hlinear]
    simpa using hquad_nonneg
  linarith

/-- If the transpose of `A x` represents the derivative of `c` at `x`, `Aplus x` is a
Moore–Penrose inverse of `A x`, the affine equality subproblem is feasible, and `σ` is
positive, the explicit corrected multiplier is a Lagrange multiplier of the subproblem. -/
theorem subproblemMultiplier_isLagrangeMultiplier
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (Aplus : EuclideanSpace ℝ (Fin n) → Matrix (Fin m) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (σ : ℝ)
    (x : EuclideanSpace ℝ (Fin n))
    (hσ : 0 < σ)
    (hA : HasFDerivAt c ((Matrix.toEuclideanLin ((A x).transpose)).toContinuousLinearMap) x)
    (hAplus : Matrix.IsMoorePenroseInverse (Aplus x) (A x))
    (hfeasible : Set.Nonempty (subproblemFeasibleSet A c x)) :
    IsSubproblemMultiplier A g c σ x
      (subproblemMultiplier g c Aplus σ x) := by
  let _ := hA
  rcases hfeasible with ⟨d0, hd0⟩
  let π := subproblemMultiplier g c Aplus σ x
  let d : EuclideanSpace ℝ (Fin n) := (σ⁻¹) • (Matrix.toEuclideanLin (A x) π - g x)
  have hrowProjector :
      Matrix.toEuclideanLin (Aplus x * A x) (c x) = c x :=
    rowProjector_apply_constraint_eq A Aplus c x hAplus hd0
  have hAπ :
      Matrix.toEuclideanLin ((A x).transpose) (Matrix.toEuclideanLin (A x) π) =
        Matrix.toEuclideanLin ((A x).transpose) (g x) - σ • c x := by
    -- Collapse the pseudoinverse formula for `π` down to the affine constraint residual.
    calc
      Matrix.toEuclideanLin ((A x).transpose) (Matrix.toEuclideanLin (A x) π)
          = Matrix.toEuclideanLin ((A x).transpose * A x) π := by
              rw [toEuclideanLin_mul_apply]
      _ = Matrix.toEuclideanLin (((A x).transpose * A x) * Aplus x)
            (g x - σ • Matrix.toEuclideanLin ((Aplus x).transpose) (c x)) := by
              simp [π, subproblemMultiplier_apply]
      _ = Matrix.toEuclideanLin ((A x).transpose)
            (g x - σ • Matrix.toEuclideanLin ((Aplus x).transpose) (c x)) := by
              rw [hAplus.transpose_mul_mul_eq]
      _ = Matrix.toEuclideanLin ((A x).transpose) (g x) -
            σ • Matrix.toEuclideanLin ((A x).transpose)
              (Matrix.toEuclideanLin ((Aplus x).transpose) (c x)) := by
              simp
      _ = Matrix.toEuclideanLin ((A x).transpose) (g x) -
            σ • Matrix.toEuclideanLin (((A x).transpose) * (Aplus x).transpose) (c x) := by
              rw [toEuclideanLin_mul_apply]
      _ = Matrix.toEuclideanLin ((A x).transpose) (g x) -
            σ • Matrix.toEuclideanLin ((Aplus x * A x).transpose) (c x) := by
              simp [Matrix.transpose_mul]
      _ = Matrix.toEuclideanLin ((A x).transpose) (g x) -
            σ • Matrix.toEuclideanLin (Aplus x * A x) (c x) := by
              rw [hAplus.2.2.2]
      _ = Matrix.toEuclideanLin ((A x).transpose) (g x) - σ • c x := by
              rw [hrowProjector]
  have hdFeasible : d ∈ subproblemFeasibleSet A c x := by
    -- The candidate direction satisfies `A(x)ᵀ d + c(x) = 0` by the projector identity above.
    rw [mem_subproblemFeasibleSet_iff]
    calc
      Matrix.toEuclideanLin ((A x).transpose) d + c x
          = σ⁻¹ •
              (Matrix.toEuclideanLin ((A x).transpose)
                (Matrix.toEuclideanLin (A x) π) -
                Matrix.toEuclideanLin ((A x).transpose) (g x)) +
              c x := by
                simp [d, LinearMap.map_sub]
      _ = σ⁻¹ • (-σ • c x) + c x := by
            rw [hAπ]
            simp
      _ = 0 := by
            simp [smul_smul, hσ.ne']
  have hstationary :
      g x + σ • d = Matrix.toEuclideanLin (A x) π := by
    -- The candidate direction was chosen to make the stationarity equation exact.
    calc
      g x + σ • d
          = g x + σ • ((σ⁻¹) • (Matrix.toEuclideanLin (A x) π - g x)) := by
              rfl
      _ = g x + (Matrix.toEuclideanLin (A x) π - g x) := by
            simp [smul_smul, hσ.ne']
      _ = Matrix.toEuclideanLin (A x) π := by
            simp
  refine ⟨d, hdFeasible, ?_, ?_⟩
  · -- A feasible stationary point minimizes the quadratic objective on the affine feasible set.
    exact isMinOn_of_subproblemStationary A g c σ x π d hσ hdFeasible hstationary
  · simpa [π] using hstationary

/-- The equality-constrained feasible set is the general feasible set specialized to equality
indices `Set.univ`, no inequality indices, and the column family of the Jacobian matrix `A(x)`. -/
theorem subproblemFeasibleSet_eq_allEqualities
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    subproblemFeasibleSet A c x =
      SmoothExactPenalty.subproblemFeasibleSet
        Set.univ (∅ : Set (Fin m)) c (SmoothExactPenalty.matrixColumnFamily A) x := by
  ext d
  constructor
  · intro hd
    constructor
    · intro i hi
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hd
      simpa [subproblemFeasibleSet, SmoothExactPenalty.subproblemFeasibleSet,
        SmoothExactPenalty.matrixColumnFamily, Matrix.col, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        Matrix.mulVec,
        dotProduct, add_comm, mul_comm] using hcoord
    · intro i hi
      simp at hi
  · intro hd
    ext i
    have hcoord := hd.1 i (by simp : i ∈ (Set.univ : Set (Fin m)))
    simpa [subproblemFeasibleSet, SmoothExactPenalty.subproblemFeasibleSet,
      SmoothExactPenalty.matrixColumnFamily, Matrix.col, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec,
      dotProduct, add_comm, mul_comm] using hcoord

/-- The equality-constrained multiplier predicate is the general subproblem multiplier predicate
specialized to equality indices `Set.univ`, no inequality indices, and the column family of
`A(x)`. -/
theorem isSubproblemMultiplier_iff_allEqualities
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin m)) :
    IsSubproblemMultiplier A g c σ x π ↔
      SmoothExactPenalty.IsSubproblemMultiplier
        Set.univ (∅ : Set (Fin m)) g c (SmoothExactPenalty.matrixColumnFamily A) σ x π (by simp) (by simp) := by
  constructor
  · rintro ⟨d, hdFeasible, hdmin, hstationary⟩
    refine SmoothExactPenalty.IsSubproblemMultiplier.ofDirection
      Set.univ (∅ : Set (Fin m)) g c (SmoothExactPenalty.matrixColumnFamily A) σ x π (by simp) (by simp) d ?_ ?_ ?_
    · simpa [subproblemFeasibleSet_eq_allEqualities
        A c x] using hdFeasible
    · simpa [subproblemFeasibleSet_eq_allEqualities
        A c x] using hdmin
    · refine ⟨?_, ?_⟩
      · simp [SmoothExactPenalty.dualFeasibleSet]
      · refine ⟨?_, ?_⟩
        · exact
            (SmoothExactPenalty.subproblemStationarity_iff_matrix
              A g σ x π d).2 hstationary
        · simp [SmoothExactPenalty.SubproblemComplementarity]
  · intro h
    rcases h.exists_direction with ⟨d, hdFeasible, hdmin, hkkt⟩
    refine ⟨d, ?_, ?_, ?_⟩
    · simpa [subproblemFeasibleSet_eq_allEqualities
        A c x] using hdFeasible
    · simpa [subproblemFeasibleSet_eq_allEqualities
        A c x] using hdmin
    · rcases hkkt with ⟨_, hfirst⟩
      rcases hfirst with ⟨hstationary, _⟩
      exact
        (SmoothExactPenalty.subproblemStationarity_iff_matrix
          A g σ x π d).1 hstationary

end ReasLib.Optimization.FletcherPenalty
