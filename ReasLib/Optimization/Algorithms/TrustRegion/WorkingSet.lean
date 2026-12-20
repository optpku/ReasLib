/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.TrustRegion.LinearizedFeasibility
public import ReasLib.Optimization.Algorithms.TrustRegion.NullSpace

/-!
# Working sets for null-space trust-region methods

A mixed equality- and inequality-constrained run records a working set of
active inequalities at each positive stage. The stored null-space basis
parametrizes directions that satisfy the homogeneous equality and
working-set linearizations. The trial step satisfies the radius bound and
the affine linearizations, with equalities on the working set and weak
inequalities outside it.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 13.
-/

@[expose] public section

namespace ReasLib.Optimization.TrustRegion

noncomputable section

/-- A recorded null-space trust-region run with a fixed inequality residual map and Jacobian map
in addition to its equality-constrained data. At every positive stage the recorded inequality
data come from evaluating these maps at the iterate, the inequality residual is nonnegative,
and every working-set index is active. The recorded basis parametrizes the homogeneous equality
and working-set system in addition to satisfying the inherited equality-kernel law. The trial
step satisfies the mixed linearized constraints and the Euclidean radius bound. -/
structure InequalityConstrainedNullSpaceTrustRegionMethod
    (n mEq mIneq t : ℕ)
    extends _root_.NullSpaceTrustRegionMethod n mEq t where
  inequalityResidualAt :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin mIneq)
  inequalityJacobianAt : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin mIneq) ℝ
  inequalityResidual : ℕ → EuclideanSpace ℝ (Fin mIneq)
  inequalityJacobian : ℕ → Matrix (Fin n) (Fin mIneq) ℝ
  workingSet : ℕ → Set (Fin mIneq)
  inequalityResidual_spec :
    ∀ k : ℕ, 1 ≤ k →
      inequalityResidual k = inequalityResidualAt (iterate k)
  inequalityJacobian_spec :
    ∀ k : ℕ, 1 ≤ k →
      inequalityJacobian k = inequalityJacobianAt (iterate k)
  iterate_inequality_feasible :
    ∀ k : ℕ, 1 ≤ k →
      ∀ i : Fin mIneq, 0 ≤ inequalityResidual k i
  workingSet_subset_activeSet :
    ∀ k : ℕ, 1 ≤ k →
      ∀ i : Fin mIneq,
        i ∈ workingSet k → inequalityResidual k i = 0
  nullSpaceBasis_parametrizes_workingLinearizedNullSpace :
    ∀ k : ℕ, 1 ≤ k →
      ∀ d : EuclideanSpace ℝ (Fin n),
        InWorkingLinearizedNullSpace
            (constraintJacobian k)
            (inequalityJacobian k)
            (workingSet k)
            d ↔
          ∃ p : EuclideanSpace ℝ (Fin t),
            d = Matrix.toEuclideanLin (nullSpaceBasis k) p
  trialStep_feasible :
    ∀ k : ℕ, 1 ≤ k →
      trialStep k ∈
        mixedLinearizedFeasibleSet
          (radius k)
          (constraintResidual k)
          (constraintJacobian k)
          (inequalityResidual k)
          (inequalityJacobian k)
          (workingSet k)

namespace InequalityConstrainedNullSpaceTrustRegionMethod

/-- The equality-constrained run underlying a mixed working-set run. -/
add_decl_doc InequalityConstrainedNullSpaceTrustRegionMethod.toNullSpaceTrustRegionMethod

variable {n mEq mIneq t : ℕ}

/-- The sequence of recorded iterates `k ↦ x_k` of a mixed working-set run. -/
def iterateSequence
    (method : InequalityConstrainedNullSpaceTrustRegionMethod n mEq mIneq t) :
    ℕ → EuclideanSpace ℝ (Fin n) :=
  method.iterate

/-- The iterate sequence at index `k` is the recorded iterate at that index. -/
theorem iterateSequence_apply
    (method : InequalityConstrainedNullSpaceTrustRegionMethod n mEq mIneq t) (k : ℕ) :
    method.iterateSequence k = method.iterate k :=
  rfl

/-- At stage `k ≥ 1`, the stored inequality residual is the fixed inequality residual map
evaluated at the iterate `x_k`. -/
theorem inequalityResidual_eq_inequalityResidualAt_iterate
    (method : InequalityConstrainedNullSpaceTrustRegionMethod n mEq mIneq t)
    (k : ℕ)
    (hk : 1 ≤ k) :
    method.inequalityResidual k = method.inequalityResidualAt (method.iterate k) :=
  method.inequalityResidual_spec k hk

/-- At stage `k ≥ 1`, the stored inequality Jacobian is the fixed inequality Jacobian map
evaluated at the iterate `x_k`. -/
theorem inequalityJacobian_eq_inequalityJacobianAt_iterate
    (method : InequalityConstrainedNullSpaceTrustRegionMethod n mEq mIneq t)
    (k : ℕ)
    (hk : 1 ≤ k) :
    method.inequalityJacobian k = method.inequalityJacobianAt (method.iterate k) :=
  method.inequalityJacobian_spec k hk

/-- At stage `k ≥ 1`, every stored inequality residual component is feasible. -/
theorem inequalityResidual_nonneg
    (method : InequalityConstrainedNullSpaceTrustRegionMethod n mEq mIneq t)
    (k : ℕ)
    (hk : 1 ≤ k)
    (i : Fin mIneq) :
    0 ≤ method.inequalityResidual k i :=
  method.iterate_inequality_feasible k hk i

/-- At stage `k ≥ 1`, each index in the recorded working set is active for the stored
inequality residual. -/
theorem workingSet_mem_inequalityResidual_eq_zero
    (method : InequalityConstrainedNullSpaceTrustRegionMethod n mEq mIneq t)
    (k : ℕ)
    (hk : 1 ≤ k)
    (i : Fin mIneq)
    (hi : i ∈ method.workingSet k) :
    method.inequalityResidual k i = 0 :=
  method.workingSet_subset_activeSet k hk i hi

/-- The recorded mixed linearized trust-region feasible set at stage `k`. -/
def feasibleSetAt
    (method : InequalityConstrainedNullSpaceTrustRegionMethod n mEq mIneq t)
    (k : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  mixedLinearizedFeasibleSet
    (method.radius k)
    (method.constraintResidual k)
    (method.constraintJacobian k)
    (method.inequalityResidual k)
    (method.inequalityJacobian k)
    (method.workingSet k)

/-- The homogeneous equality-plus-working-set linearized system at stage `k`. -/
def workingLinearizedNullSpaceAt
    (method : InequalityConstrainedNullSpaceTrustRegionMethod n mEq mIneq t)
    (k : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {d |
    InWorkingLinearizedNullSpace
      (method.constraintJacobian k)
      (method.inequalityJacobian k)
      (method.workingSet k)
      d}

/-- Membership in `method.workingLinearizedNullSpaceAt k` is exactly the homogeneous working
linearized null-space condition recorded at stage `k`. -/
theorem mem_workingLinearizedNullSpaceAt_iff
    (method : InequalityConstrainedNullSpaceTrustRegionMethod n mEq mIneq t)
    (k : ℕ)
    (d : EuclideanSpace ℝ (Fin n)) :
    d ∈ method.workingLinearizedNullSpaceAt k ↔
      InWorkingLinearizedNullSpace
        (method.constraintJacobian k)
        (method.inequalityJacobian k)
        (method.workingSet k)
        d :=
  Iff.rfl

/-- At stage `k ≥ 1`, the stored basis `method.nullSpaceBasis k` parametrizes the null space of
the combined equality and active-inequality linearization. -/
theorem mem_workingLinearizedNullSpaceAt_iff_exists
    (method : InequalityConstrainedNullSpaceTrustRegionMethod n mEq mIneq t)
    (k : ℕ)
    (hk : 1 ≤ k)
    (d : EuclideanSpace ℝ (Fin n)) :
    d ∈ method.workingLinearizedNullSpaceAt k ↔
      ∃ p : EuclideanSpace ℝ (Fin t),
        d = Matrix.toEuclideanLin (method.nullSpaceBasis k) p := by
  simpa [workingLinearizedNullSpaceAt] using
    method.nullSpaceBasis_parametrizes_workingLinearizedNullSpace k hk d

/-- Unfolding `method.feasibleSetAt k` gives the mixed linearized trust-region feasible set
stored at stage `k`. -/
theorem feasibleSetAt_eq
    (method : InequalityConstrainedNullSpaceTrustRegionMethod n mEq mIneq t)
    (k : ℕ) :
    method.feasibleSetAt k =
      mixedLinearizedFeasibleSet
        (method.radius k)
        (method.constraintResidual k)
        (method.constraintJacobian k)
        (method.inequalityResidual k)
        (method.inequalityJacobian k)
        (method.workingSet k) := rfl

/-- The stored trial step at stage `k` lies in the recorded mixed feasible set. -/
theorem trialStep_mem_feasibleSetAt
    (method : InequalityConstrainedNullSpaceTrustRegionMethod n mEq mIneq t)
    (k : ℕ)
    (hk : 1 ≤ k) :
    method.trialStep k ∈ method.feasibleSetAt k := by
  simpa [feasibleSetAt] using method.trialStep_feasible k hk

end InequalityConstrainedNullSpaceTrustRegionMethod

end
end ReasLib.Optimization.TrustRegion

end
