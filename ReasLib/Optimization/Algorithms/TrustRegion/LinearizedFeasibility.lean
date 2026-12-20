/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Constraints.Residual
public import ReasLib.Analysis.Normed.Lp.CoordinateNorm

/-!
# Linearized feasibility in a trust region

The scaled affine residual is `θ c + Aᵀ d`. Feasibility sets its equality
block to zero and requires nonnegative entries in its inequality block,
together with a bound on the step in a supplied norm.

The mixed Euclidean formulation treats working-set inequalities as
affine equalities and requires nonnegative residuals outside the working
set. The associated homogeneous null space uses the equality Jacobian
and the Jacobian columns for the working set.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 13.
-/

@[expose] public section

namespace ReasLib.Optimization.TrustRegion

open ReasLib.Optimization.Constraints

noncomputable section

variable {m n : ℕ}

/-- A step satisfies the chosen trust-region bound exactly when the chosen vector norm
`ρ` is at most `Δ` on the coordinate realization `d.ofLp`. -/
def InTrustRegion
    (ρ : (Fin n → ℝ) → ℝ) [IsVectorNorm ρ] (Δ : ℝ) (d : EuclideanSpace ℝ (Fin n)) : Prop :=
  ρ d.ofLp ≤ Δ

/-- The trust-region condition is the bound on the supplied norm of the step coordinates. -/
theorem inTrustRegion_iff
    (ρ : (Fin n → ℝ) → ℝ) [IsVectorNorm ρ] (Δ : ℝ) (d : EuclideanSpace ℝ (Fin n)) :
    InTrustRegion ρ Δ d ↔ ρ d.ofLp ≤ Δ :=
  Iff.rfl

/-- A step satisfies the scaled linearized constraints when equality-block coordinates vanish
and inequality-block coordinates are nonnegative after replacing `c` by `θ • c`. -/
def ScaledLinearizedFeasible
    (eqCount : ℕ) (θ : ℝ) (c : EuclideanSpace ℝ (Fin m)) (A : Matrix (Fin n) (Fin m) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i : Fin m, i.1 < eqCount → linearizedResidual (θ • c) A d i = 0) ∧
    ∀ i : Fin m, eqCount ≤ i.1 → 0 ≤ linearizedResidual (θ • c) A d i

/-- The scaled affine residual vanishes below the cutoff and is nonnegative at or above it. -/
theorem scaledLinearizedFeasible_iff
    (eqCount : ℕ) (θ : ℝ) (c : EuclideanSpace ℝ (Fin m)) (A : Matrix (Fin n) (Fin m) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    ScaledLinearizedFeasible eqCount θ c A d ↔
      (∀ i : Fin m, i.1 < eqCount → linearizedResidual (θ • c) A d i = 0) ∧
        ∀ i : Fin m, eqCount ≤ i.1 → 0 ≤ linearizedResidual (θ • c) A d i :=
  Iff.rfl

/-- The feasible set cut out by the trust-region bound `ρ d ≤ Δ` together with the scaled
linearized constraints. -/
def scaledFeasibleSet
    (ρ : (Fin n → ℝ) → ℝ) [IsVectorNorm ρ] (eqCount : ℕ) (Δ θ : ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (A : Matrix (Fin n) (Fin m) ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {d | InTrustRegion ρ Δ d ∧
      ScaledLinearizedFeasible eqCount θ c A d}

/-- Membership in `scaledFeasibleSet ρ eqCount Δ θ c A` is exactly the trust-region
bound together with the scaled linearized constraints. -/
theorem mem_scaledFeasibleSet_iff
    (ρ : (Fin n → ℝ) → ℝ) [IsVectorNorm ρ] (eqCount : ℕ) (Δ θ : ℝ)
    (c : EuclideanSpace ℝ (Fin m)) (A : Matrix (Fin n) (Fin m) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    d ∈ scaledFeasibleSet ρ eqCount Δ θ c A ↔
      InTrustRegion ρ Δ d ∧
        ScaledLinearizedFeasible eqCount θ c A d :=
  Iff.rfl

/-- A zero equality cutoff leaves only the coordinatewise inequalities `0 ≤ θk • ck + Akᵀ d`. -/
theorem scaledLinearizedFeasible_zero_iff
    (ck : EuclideanSpace ℝ (Fin m)) (Ak : Matrix (Fin n) (Fin m) ℝ) (θk : ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    ScaledLinearizedFeasible 0 θk ck Ak d ↔
      ∀ i : Fin m, 0 ≤ linearizedResidual (θk • ck) Ak d i := by
  rw [scaledLinearizedFeasible_iff]
  constructor
  · intro h i
    exact h.2 i (Nat.zero_le _)
  · intro h
    refine ⟨?_, ?_⟩
    · intro i hi
      exact (Nat.not_lt_zero _ hi).elim
    · intro i _
      exact h i

/-- With a Euclidean norm bound and a zero equality cutoff, feasible steps have norm at most
`Δk` and nonnegative scaled affine residual coordinates. -/
theorem mem_scaledFeasibleSet_l2_zero_iff
    (ck : EuclideanSpace ℝ (Fin m)) (Ak : Matrix (Fin n) (Fin m) ℝ) (θk Δk : ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    d ∈ scaledFeasibleSet l2Norm 0 Δk θk ck Ak ↔
      ‖d‖ ≤ Δk ∧
        ∀ i : Fin m, 0 ≤ linearizedResidual (θk • ck) Ak d i := by
  rw [mem_scaledFeasibleSet_iff, inTrustRegion_iff, scaledLinearizedFeasible_zero_iff]
  simp only [l2Norm, lpNorm, WithLp.toLp_ofLp]

variable {mEq mIneq : ℕ}

/-- The homogeneous working linearized constraint system uses the equality Jacobian together
with the rows of the transposed inequality Jacobian indexed by the working set. -/
def InWorkingLinearizedNullSpace
    (AEq : Matrix (Fin n) (Fin mEq) ℝ) (AIneq : Matrix (Fin n) (Fin mIneq) ℝ)
    (workingSet : Set (Fin mIneq)) (d : EuclideanSpace ℝ (Fin n)) : Prop :=
  Matrix.toEuclideanLin AEq.transpose d = 0 ∧
    ∀ i : Fin mIneq,
      i ∈ workingSet → Matrix.toEuclideanLin AIneq.transpose d i = 0

/-- Unfolding `InWorkingLinearizedNullSpace AEq AIneq workingSet d` gives the homogeneous
equality conditions defining the working linearized null space. -/
theorem inWorkingLinearizedNullSpace_iff
    (AEq : Matrix (Fin n) (Fin mEq) ℝ) (AIneq : Matrix (Fin n) (Fin mIneq) ℝ)
    (workingSet : Set (Fin mIneq)) (d : EuclideanSpace ℝ (Fin n)) :
    InWorkingLinearizedNullSpace AEq AIneq workingSet d ↔
      Matrix.toEuclideanLin AEq.transpose d = 0 ∧
        ∀ i : Fin mIneq,
          i ∈ workingSet → Matrix.toEuclideanLin AIneq.transpose d i = 0 :=
  Iff.rfl

/-- The linearized inequality constraints are imposed as equalities on the working set and
weak inequalities off the working set. -/
def WorkingSetLinearizedFeasible
    (cIneq : EuclideanSpace ℝ (Fin mIneq)) (AIneq : Matrix (Fin n) (Fin mIneq) ℝ)
    (workingSet : Set (Fin mIneq)) (d : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i : Fin mIneq,
      i ∈ workingSet → linearizedResidual cIneq AIneq d i = 0) ∧
    ∀ i : Fin mIneq,
      i ∉ workingSet → 0 ≤ linearizedResidual cIneq AIneq d i

/-- Unfolding `WorkingSetLinearizedFeasible cIneq AIneq workingSet d` gives the
active-set equality conditions and inactive-set inequality conditions. -/
theorem workingSetLinearizedFeasible_iff
    (cIneq : EuclideanSpace ℝ (Fin mIneq)) (AIneq : Matrix (Fin n) (Fin mIneq) ℝ)
    (workingSet : Set (Fin mIneq)) (d : EuclideanSpace ℝ (Fin n)) :
    WorkingSetLinearizedFeasible cIneq AIneq workingSet d ↔
      (∀ i : Fin mIneq,
          i ∈ workingSet → linearizedResidual cIneq AIneq d i = 0) ∧
        ∀ i : Fin mIneq,
          i ∉ workingSet → 0 ≤ linearizedResidual cIneq AIneq d i :=
  Iff.rfl

/-- The mixed linearized feasible set bounds the Euclidean step norm by `Δ`, sets the affine
equality residual to zero, and imposes the working-set conditions on the affine inequality residual. -/
def mixedLinearizedFeasibleSet
    (Δ : ℝ)
    (cEq : EuclideanSpace ℝ (Fin mEq)) (AEq : Matrix (Fin n) (Fin mEq) ℝ)
    (cIneq : EuclideanSpace ℝ (Fin mIneq)) (AIneq : Matrix (Fin n) (Fin mIneq) ℝ)
    (workingSet : Set (Fin mIneq)) : Set (EuclideanSpace ℝ (Fin n)) :=
  {d |
    ‖d‖ ≤ Δ ∧
      linearizedResidual cEq AEq d = 0 ∧
      WorkingSetLinearizedFeasible cIneq AIneq workingSet d}

/-- Membership in `mixedLinearizedFeasibleSet Δ cEq AEq cIneq AIneq workingSet` is
exactly the trust-region bound together with the mixed linearized equality/inequality
constraints. -/
theorem mem_mixedLinearizedFeasibleSet_iff
    (Δ : ℝ)
    (cEq : EuclideanSpace ℝ (Fin mEq)) (AEq : Matrix (Fin n) (Fin mEq) ℝ)
    (cIneq : EuclideanSpace ℝ (Fin mIneq)) (AIneq : Matrix (Fin n) (Fin mIneq) ℝ)
    (workingSet : Set (Fin mIneq)) (d : EuclideanSpace ℝ (Fin n)) :
    d ∈ mixedLinearizedFeasibleSet Δ cEq AEq cIneq AIneq workingSet ↔
      ‖d‖ ≤ Δ ∧
        linearizedResidual cEq AEq d = 0 ∧
        WorkingSetLinearizedFeasible cIneq AIneq workingSet d :=
  Iff.rfl

end
end ReasLib.Optimization.TrustRegion

end
