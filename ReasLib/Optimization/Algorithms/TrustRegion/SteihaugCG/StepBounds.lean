/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.TrustRegion.SteihaugCG.Identities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Model decrease and step bounds for Steihaug CG

For a symmetric Hessian approximation and a run with a continuing interior
history, a continuing conjugate-gradient update strictly decreases the
quadratic model and increases the weighted norm of the step.

The returned step lies within the weighted trust region. A residual stop
returns the new interior step, whereas a boundary hit or nonpositive
curvature returns a step of norm exactly equal to the radius. The
non-initial exit bounds compare the returned norm with the norm before
the final iteration.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 6.
-/

noncomputable section

section

variable {n : ℕ}

namespace SteihaugCGAlgorithm

/-- At iteration `j`, the continuing trial step lies strictly inside the trust region and its
residual norm is strictly below the stopping threshold. -/
public abbrev residualStopAt
    (A : SteihaugCGAlgorithm n) (j : ℕ) : Prop :=
  A.continuingIteration j ∧
    A.weightedNorm (A.step (j + 1)) < A.Δ ∧
    A.residualNorm (j + 1) < A.residualThreshold

/-- At iteration `j`, the continuing trial step reaches or exceeds the weighted trust-region radius. -/
public abbrev boundaryStopAt
    (A : SteihaugCGAlgorithm n) (j : ℕ) : Prop :=
  A.continuingIteration j ∧
    A.Δ ≤ A.weightedNorm (A.step (j + 1))

/-- At active iteration `j`, the Hessian has nonpositive curvature along the search direction. -/
public abbrev negativeCurvatureStopAt
    (A : SteihaugCGAlgorithm n) (j : ℕ) : Prop :=
  A.activeIteration j ∧
    matrixQuadratic A.hessianApprox (A.searchDirection j) ≤ 0

/-- At iteration `j`, the run exits by the interior residual test, the boundary test, or
nonpositive curvature. -/
public abbrev terminalStopAt
    (A : SteihaugCGAlgorithm n) (j : ℕ) : Prop :=
  A.residualStopAt j ∨ A.boundaryStopAt j ∨ A.negativeCurvatureStopAt j

/-- Either the initial residual stop occurs, or a non-initial terminal branch occurs at stage
`j`. -/
public abbrev initialOrTerminalStopAt
    (A : SteihaugCGAlgorithm n) (j : ℕ) : Prop :=
  A.initialResidualNorm < A.residualThreshold ∨ A.terminalStopAt j

/-- Positive curvature on a continuing iteration forces the search direction to be nonzero. -/
private theorem searchDirection_ne_zero_of_continuing
    (A : SteihaugCGAlgorithm n) {j : ℕ}
    (hContinue : A.continuingIteration j) :
    A.searchDirection j ≠ 0 := by
  -- A zero search direction would make the curvature term vanish, contradicting continuation.
  intro hZero
  have hCurvaturePos :
      0 < matrixQuadratic A.hessianApprox (A.searchDirection j) :=
    A.continuingCurvaturePos j hContinue
  have hCurvatureZero :
      matrixQuadratic A.hessianApprox (A.searchDirection j) = 0 := by
    simp [matrixQuadratic, hZero]
  linarith

/-- At a continuing initial iteration, the residual pairing `g₀ᵀ v₀` is strictly positive. -/
private theorem residualPairing_pos_at_zero
    (A : SteihaugCGAlgorithm n)
    (hContinue : A.continuingIteration 0) :
    0 < A.residualPairing 0 := by
  -- Step `0` has `d₀ = -v₀`, so positive curvature forces `v₀ ≠ 0`.
  have hDirectionNe : A.searchDirection 0 ≠ 0 :=
    searchDirection_ne_zero_of_continuing A hContinue
  have hPreconditionedNe : (A.preconditionedGradient 0).ofLp ≠ 0 := by
    intro hZero
    have hPreconditionedZero : A.preconditionedGradient 0 = 0 := by
      simpa using hZero
    apply hDirectionNe
    rw [A.searchDirectionZero, hPreconditionedZero]
    simp
  have hBridge :
      A.weightMatrix.mulVec (A.preconditionedGradient 0).ofLp = (A.gradient 0).ofLp := by
    -- The owner stores `v₀ = W⁻¹ g₀`, so one multiplication by `W` recovers `g₀`.
    rw [A.preconditionedGradientZero, A.gradientZero]
    simp [Matrix.mulVec_mulVec, A.weightMatrixMulInv, Matrix.one_mulVec]
  have hPositive :
      0 <
        dotProduct (A.preconditionedGradient 0).ofLp
          (A.weightMatrix.mulVec (A.preconditionedGradient 0).ofLp) :=
    A.weightMatrixPosDef.dotProduct_mulVec_pos hPreconditionedNe
  -- Rewrite the positive-definite form back into the residual pairing.
  calc
    0 <
        dotProduct (A.preconditionedGradient 0).ofLp
          (A.weightMatrix.mulVec (A.preconditionedGradient 0).ofLp) := hPositive
    _ = A.residualPairing 0 := by
        rw [hBridge]
        simp [SteihaugCGAlgorithm.residualPairing, steihaugResidualPairingAt,
          steihaugResidualPairing, dotProduct_comm]

/-- The residual pairing `g_jᵀ v_j` is positive at a continuing iteration reached through
continuing interior steps that pass the residual stopping test. -/
private theorem residualPairing_pos_of_continuing
    (A : SteihaugCGAlgorithm n) {j : ℕ}
    (hHistory : ∀ k : ℕ, k < j → A.continuingIteration k)
    (hInterior : ∀ k : ℕ, k < j → A.weightedNorm (A.step (k + 1)) < A.Δ)
    (hResidual : ∀ k : ℕ, k < j → A.residualThreshold ≤ A.residualNorm (k + 1))
    (hContinue : A.continuingIteration j) :
    0 < A.residualPairing j := by
  cases j with
  | zero =>
      -- The first continuing iterate is handled directly from `d₀ = -v₀`.
      exact residualPairing_pos_at_zero A hContinue
  | succ j =>
      -- For later iterates, the residual lower bound at the previous step gives positivity.
      have hContinueZero : A.continuingIteration 0 :=
        hHistory 0 (Nat.succ_pos j)
      have hResidualZeroPos : 0 < A.residualPairing 0 :=
        residualPairing_pos_at_zero A hContinueZero
      have hInitialNormPos : 0 < A.initialResidualNorm := by
        have hInitialSqrtPos : 0 < Real.sqrt (A.residualPairing 0) :=
          Real.sqrt_pos.2 hResidualZeroPos
        simpa [SteihaugCGAlgorithm.initialResidualNorm, steihaugInitialResidualNorm,
          SteihaugCGAlgorithm.residualNorm, steihaugResidualNormAt, steihaugResidualNorm,
          SteihaugCGAlgorithm.residualPairing, steihaugResidualPairingAt] using hInitialSqrtPos
      have hThresholdPos : 0 < A.residualThreshold := by
        -- The trust-region tolerance is `ε > 0` times the strictly positive initial norm.
        simpa [SteihaugCGAlgorithm.residualThreshold, steihaugResidualThreshold] using
          mul_pos A.epsilonPos hInitialNormPos
      have hResidualNormPos : 0 < A.residualNorm (j + 1) :=
        lt_of_lt_of_le hThresholdPos (hResidual j (Nat.lt_succ_self j))
      have hSqrtPos : 0 < Real.sqrt (A.residualPairing (j + 1)) := by
        simpa [SteihaugCGAlgorithm.residualNorm, steihaugResidualNormAt, steihaugResidualNorm,
          SteihaugCGAlgorithm.residualPairing, steihaugResidualPairingAt]
          using hResidualNormPos
      simpa using (Real.sqrt_pos.1 hSqrtPos)

/-- The update coefficient `α_j` is positive at a continuing iteration reached through
continuing interior steps that pass the residual stopping test. -/
private theorem alpha_pos_of_continuing
    (A : SteihaugCGAlgorithm n) {j : ℕ}
    (hHistory : ∀ k : ℕ, k < j → A.continuingIteration k)
    (hInterior : ∀ k : ℕ, k < j → A.weightedNorm (A.step (k + 1)) < A.Δ)
    (hResidual : ∀ k : ℕ, k < j → A.residualThreshold ≤ A.residualNorm (k + 1))
    (hContinue : A.continuingIteration j) :
    0 < A.α j := by
  -- The owner formula for `α_j` has a positive numerator and denominator.
  rw [A.alphaUpdate j hContinue]
  exact div_pos
    (residualPairing_pos_of_continuing A hHistory hInterior hResidual hContinue)
    (A.continuingCurvaturePos j hContinue)

/-- An iterate reached through continuing iterations is the sum of the previous scaled search
directions. -/
private theorem step_eq_sum_searchDirections
    (A : SteihaugCGAlgorithm n) (j : ℕ)
    (hHistory : ∀ k : ℕ, k < j → A.continuingIteration k) :
    A.step j = Finset.sum (Finset.range j) (fun k ↦ A.α k • A.searchDirection k) := by
  induction j with
  | zero =>
      -- The initial iterate is the empty sum because `s₀ = 0`.
      simp [A.stepZero]
  | succ j ih =>
      have hContinue : A.continuingIteration j := hHistory j (Nat.lt_succ_self j)
      have ih' := ih (fun k hk => hHistory k (Nat.lt_trans hk (Nat.lt_succ_self j)))
      -- Append the current `α_j d_j` update to the previous partial sum.
      calc
        A.step (j + 1) = A.step j + A.α j • A.searchDirection j := by
          rw [A.step_next_eq hContinue]
        _ = Finset.sum (Finset.range j) (fun k ↦ A.α k • A.searchDirection k) +
              A.α j • A.searchDirection j := by
          rw [ih']
        _ = Finset.sum (Finset.range (j + 1)) (fun k ↦ A.α k • A.searchDirection k) := by
          rw [Finset.sum_range_succ]

/-- For a symmetric Hessian approximation, the mixed pairing `s_jᵀ W d_j` is nonnegative
at a continuing iteration reached through continuing interior steps that pass the residual
stopping test. -/
private theorem step_searchDirection_weightMatrix_nonneg
    (A : SteihaugCGAlgorithm n) {j : ℕ}
    (hSymm : A.hessianApprox.IsSymm)
    (hHistory : ∀ k : ℕ, k < j → A.continuingIteration k)
    (hInterior : ∀ k : ℕ, k < j → A.weightedNorm (A.step (k + 1)) < A.Δ)
    (hResidual : ∀ k : ℕ, k < j → A.residualThreshold ≤ A.residualNorm (k + 1))
    (hContinue : A.continuingIteration j) :
    0 ≤ dotProduct (A.step j) (A.weightMatrix.mulVec (A.searchDirection j)) := by
  cases j with
  | zero =>
      -- The initial step is zero, so the mixed pairing vanishes.
      simp [A.stepZero]
  | succ j =>
      have hResidualPos :
          0 < A.residualPairing (j + 1) :=
        residualPairing_pos_of_continuing A hHistory hInterior hResidual hContinue
      have hStepSumOfLp :
          (A.step (j + 1)).ofLp =
            Finset.sum (Finset.range (j + 1))
              (fun k ↦ (A.α k • A.searchDirection k).ofLp) := by
        simpa using congrArg WithLp.ofLp
          (step_eq_sum_searchDirections A (j + 1) hHistory)
      change
        0 ≤
          (A.step (j + 1)).ofLp ⬝ᵥ
            Matrix.mulVec A.weightMatrix (A.searchDirection (j + 1)).ofLp
      rw [hStepSumOfLp, sum_dotProduct]
      -- Expand `s_(j+1)` as a sum of previous directions and prove each term is nonnegative.
      refine Finset.sum_nonneg ?_
      intro k hk
      have hklt : k < j + 1 := Finset.mem_range.mp hk
      have hContinueK : A.continuingIteration k := hHistory k hklt
      have hHistoryK : ∀ t : ℕ, t < k → A.continuingIteration t := fun t ht =>
        hHistory t (Nat.lt_trans ht hklt)
      have hInteriorK : ∀ t : ℕ, t < k → A.weightedNorm (A.step (t + 1)) < A.Δ := fun t ht =>
        hInterior t (Nat.lt_trans ht hklt)
      have hResidualK : ∀ t : ℕ, t < k → A.residualThreshold ≤ A.residualNorm (t + 1) := fun t ht =>
        hResidual t (Nat.lt_trans ht hklt)
      have hAlphaPosK : 0 < A.α k :=
        alpha_pos_of_continuing A hHistoryK hInteriorK hResidualK hContinueK
      have hResidualPosK : 0 < A.residualPairing k :=
        residualPairing_pos_of_continuing A hHistoryK hInteriorK hResidualK hContinueK
      have hSelfPos :
          0 <
            dotProduct (A.searchDirection k).ofLp
              (A.weightMatrix.mulVec (A.searchDirection k).ofLp) :=
        A.weightMatrixPosDef.dotProduct_mulVec_pos
          (by simpa using searchDirection_ne_zero_of_continuing A hContinueK)
      have hRatio :
          dotProduct (A.searchDirection k) (A.weightMatrix.mulVec (A.searchDirection (j + 1))) =
            (A.residualPairing (j + 1) / A.residualPairing k) *
              dotProduct (A.searchDirection k) (A.weightMatrix.mulVec (A.searchDirection k)) :=
        A.searchDirection_weightMatrix_eq_ratio hSymm (Nat.le_of_lt hklt) hHistory hInterior
          hResidual (ne_of_gt (A.continuingCurvaturePos k hContinueK))
      have hTermEq :
          (A.α k • A.searchDirection k).ofLp ⬝ᵥ
              Matrix.mulVec A.weightMatrix (A.searchDirection (j + 1)).ofLp =
            A.α k *
              ((A.searchDirection k).ofLp ⬝ᵥ
                Matrix.mulVec A.weightMatrix (A.searchDirection (j + 1)).ofLp) := by
        simp [smul_dotProduct, smul_eq_mul]
      -- Each summand is `α_k` times a positive ratio times a positive self-pairing.
      rw [hTermEq, hRatio]
      exact mul_nonneg hAlphaPosK.le <|
        mul_nonneg (div_pos hResidualPos hResidualPosK).le hSelfPos.le

/-- For a symmetric Hessian approximation, a continuing Steihaug-CG step strictly decreases
the quadratic model if all earlier iterations continued, stayed strictly inside the trust region,
and passed the residual stopping test. -/
public theorem quadraticModel_step_succ_lt
    (A : SteihaugCGAlgorithm n) (f : ℝ) {j : ℕ}
    (hSymm : A.hessianApprox.IsSymm)
    (hHistory : ∀ k : ℕ, k < j → A.continuingIteration k)
    (hInterior : ∀ k : ℕ, k < j → A.weightedNorm (A.step (k + 1)) < A.Δ)
    (hResidual : ∀ k : ℕ, k < j → A.residualThreshold ≤ A.residualNorm (k + 1))
    (hContinue : A.continuingIteration j) :
    A.quadraticModel f (A.step (j + 1)) < A.quadraticModel f (A.step j) := by
  have hStepEq :=
    A.quadraticModel_step_succ_eq_sub f j hSymm hHistory hInterior hResidual hContinue
  have hResidualPos :
      0 < A.residualPairing j :=
    residualPairing_pos_of_continuing A hHistory hInterior hResidual hContinue
  have hCurvaturePos :
      0 < matrixQuadratic A.hessianApprox (A.searchDirection j) :=
    A.continuingCurvaturePos j hContinue
  have hDecrementPos :
      0 <
        (1 / 2 : ℝ) * (A.residualPairing j) ^ (2 : ℕ) /
          matrixQuadratic A.hessianApprox (A.searchDirection j) := by
    -- The imported decrement formula is strict because both the residual pairing and curvature
    -- denominator are strictly positive.
    exact div_pos (mul_pos (by norm_num) (pow_pos hResidualPos 2)) hCurvaturePos
  -- Convert the exact decrement formula into the strict inequality.
  calc
    A.quadraticModel f (A.step (j + 1))
        = A.quadraticModel f (A.step j) -
            (1 / 2 : ℝ) * (A.residualPairing j) ^ (2 : ℕ) /
              matrixQuadratic A.hessianApprox (A.searchDirection j) := hStepEq
    _ < A.quadraticModel f (A.step j) := sub_lt_self _ hDecrementPos

/-- The initial PCG iterate is the zero step, so `‖s₀‖_W = 0`. -/
@[simp] public theorem weightedNorm_step_zero
    (A : SteihaugCGAlgorithm n) :
    A.weightedNorm (A.step 0) = 0 := by
  -- The owner stores `s₀ = 0`, so the weighted norm is the square root of zero.
  simp [steihaugWeightedNorm, matrixQuadratic, A.stepZero]

/-- An iterate reached after continuing trial steps strictly inside the trust region has
weighted norm strictly below the radius. -/
private theorem step_lt_radius_of_history
    (A : SteihaugCGAlgorithm n) {j : ℕ}
    (hHistory : ∀ k : ℕ, k < j → A.continuingIteration k)
    (hInterior : ∀ k : ℕ, k < j → A.weightedNorm (A.step (k + 1)) < A.Δ) :
    A.weightedNorm (A.step j) < A.Δ := by
  cases j with
  | zero =>
      -- The initial step has zero weighted norm, and the trust-region radius is positive.
      rw [A.weightedNorm_step_zero]
      exact A.radiusPos
  | succ j =>
      -- Later iterates use the stored interior history at the predecessor.
      exact hInterior j (Nat.lt_succ_self j)

/-- For a symmetric Hessian approximation, a continuing Steihaug-CG step strictly increases
the weighted norm if all earlier iterations continued, stayed strictly inside the trust region,
and passed the residual stopping test. -/
public theorem weightedNorm_step_succ_lt
    (A : SteihaugCGAlgorithm n) {j : ℕ}
    (hSymm : A.hessianApprox.IsSymm)
    (hHistory : ∀ k : ℕ, k < j → A.continuingIteration k)
    (hInterior : ∀ k : ℕ, k < j → A.weightedNorm (A.step (k + 1)) < A.Δ)
    (hResidual : ∀ k : ℕ, k < j → A.residualThreshold ≤ A.residualNorm (k + 1))
    (hContinue : A.continuingIteration j) :
    A.weightedNorm (A.step j) < A.weightedNorm (A.step (j + 1)) := by
  have hAlphaPos : 0 < A.α j :=
    alpha_pos_of_continuing A hHistory hInterior hResidual hContinue
  have hCrossNonneg :
      0 ≤ dotProduct (A.step j) (A.weightMatrix.mulVec (A.searchDirection j)) :=
    step_searchDirection_weightMatrix_nonneg A hSymm hHistory hInterior hResidual hContinue
  have hSelfPos :
      0 < dotProduct (A.searchDirection j).ofLp
        (A.weightMatrix.mulVec (A.searchDirection j).ofLp) :=
    A.weightMatrixPosDef.dotProduct_mulVec_pos
      (by simpa using searchDirection_ne_zero_of_continuing A hContinue)
  have hWeightSymm : A.weightMatrix.IsSymm := by
    simpa using A.weightMatrixPosDef.1
  have hCrossEq :
      dotProduct (A.searchDirection j) (A.weightMatrix.mulVec (A.step j)) =
        dotProduct (A.step j) (A.weightMatrix.mulVec (A.searchDirection j)) := by
    -- Symmetry of `W` turns the two mixed quadratic terms into the same pairing.
    simpa [hWeightSymm.eq, dotProduct_comm] using
      (Matrix.dotProduct_transpose_mulVec (A := A.weightMatrix)
        (x := A.step j) (y := A.searchDirection j)).symm
  have hExpand :
      matrixQuadratic A.weightMatrix (A.step (j + 1)) =
        matrixQuadratic A.weightMatrix (A.step j) +
          2 * A.α j * dotProduct (A.step j) (A.weightMatrix.mulVec (A.searchDirection j)) +
          (A.α j) ^ (2 : ℕ) *
            dotProduct (A.searchDirection j) (A.weightMatrix.mulVec (A.searchDirection j)) := by
    -- Expand the weighted norm square of `s_(j+1) = s_j + α_j d_j`.
    rw [A.step_next_eq hContinue]
    simp [matrixQuadratic, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
      add_dotProduct, dotProduct_smul, smul_dotProduct, hCrossEq]
    ring
  have hQuadraticNonneg :
      0 ≤ matrixQuadratic A.weightMatrix (A.step j) := by
    simpa [matrixQuadratic] using
      A.weightMatrixPosDef.posSemidef.dotProduct_mulVec_nonneg (A.step j)
  have hQuadraticStrict :
      matrixQuadratic A.weightMatrix (A.step j) <
        matrixQuadratic A.weightMatrix (A.step (j + 1)) := by
    have hCrossTermNonneg :
        0 ≤
          2 * A.α j * dotProduct (A.step j) (A.weightMatrix.mulVec (A.searchDirection j)) := by
      have hTwoAlphaNonneg : 0 ≤ 2 * A.α j := by
        nlinarith
      exact mul_nonneg hTwoAlphaNonneg hCrossNonneg
    have hSelfTermPos :
        0 <
          (A.α j) ^ (2 : ℕ) *
            dotProduct (A.searchDirection j) (A.weightMatrix.mulVec (A.searchDirection j)) := by
      exact mul_pos (pow_pos hAlphaPos 2) hSelfPos
    -- The self term is strictly positive, so the new weighted quadratic form strictly grows.
    rw [hExpand]
    linarith
  -- Convert strict growth of the weighted quadratic form into strict growth of weighted norms.
  simpa [SteihaugCGAlgorithm.weightedNorm, steihaugWeightedNorm] using
    Real.sqrt_lt_sqrt hQuadraticNonneg hQuadraticStrict

/-- If all earlier indices needed to reach `j` are genuine Steihaug-CG iterations that stay
inside the trust region and do not trigger the residual stopping test, and iteration `j` is a
continuing Steihaug-CG step that stays inside the trust region and triggers the residual stopping
test at `s_(j + 1)`, then `s_j` has strictly smaller weighted norm than the returned step, and
the returned step remains in the weighted trust region. -/
public theorem step_lt_returned_and_le_radius_of_residualStop
    (A : SteihaugCGAlgorithm n) {j : ℕ}
    (hSymm : A.hessianApprox.IsSymm)
    (hHistory : ∀ k : ℕ, k < j → A.continuingIteration k)
    (hInteriorHistory : ∀ k : ℕ, k < j → A.weightedNorm (A.step (k + 1)) < A.Δ)
    (hResidualHistory : ∀ k : ℕ, k < j → A.residualThreshold ≤ A.residualNorm (k + 1))
    (hContinue : A.continuingIteration j)
    (hInterior : A.weightedNorm (A.step (j + 1)) < A.Δ)
    (hResidualStop : A.residualNorm (j + 1) < A.residualThreshold) :
    A.weightedNorm (A.step j) < A.weightedNorm A.returnedStep ∧
      A.weightedNorm A.returnedStep ≤ A.Δ := by
  -- The residual-stop branch returns exactly the interior iterate `s_(j+1)`.
  rw [A.residualStop j hContinue hInterior hResidualStop]
  refine ⟨?_, le_of_lt hInterior⟩
  exact A.weightedNorm_step_succ_lt hSymm hHistory hInteriorHistory hResidualHistory hContinue

/-- If all earlier indices `k < j` are genuine continuing Steihaug-CG steps that stay inside the
trust region and do not trigger the residual stopping test, and iteration `j` is a continuing
Steihaug-CG step whose trial step reaches or overshoots the trust-region boundary, then `s_j`
has strictly smaller weighted norm than the returned boundary step, and the returned step lies
exactly on the boundary of the weighted trust region. -/
public theorem step_lt_returned_and_eq_radius_of_boundary
    (A : SteihaugCGAlgorithm n) {j : ℕ}
    (hHistory : ∀ k : ℕ, k < j → A.continuingIteration k)
    (hInterior : ∀ k : ℕ, k < j → A.weightedNorm (A.step (k + 1)) < A.Δ)
    (_hResidual : ∀ k : ℕ, k < j → A.residualThreshold ≤ A.residualNorm (k + 1))
    (hContinue : A.continuingIteration j)
    (hOvershoot : A.Δ ≤ A.weightedNorm (A.step (j + 1))) :
    A.weightedNorm (A.step j) < A.weightedNorm A.returnedStep ∧
      A.weightedNorm A.returnedStep = A.Δ := by
  have hStepLtRadius : A.weightedNorm (A.step j) < A.Δ :=
    step_lt_radius_of_history A hHistory hInterior
  have hReturnedRadius :
      A.weightedNorm A.returnedStep = A.Δ := by
    -- The boundary branch replaces the overshoot by the unique boundary point on the same ray.
    rw [A.boundaryReturnedStep j hContinue hOvershoot]
    exact A.boundaryOnSphere j hContinue hOvershoot
  exact ⟨by simpa [hReturnedRadius] using hStepLtRadius, hReturnedRadius⟩

/-- If all earlier indices `k < j` are genuine continuing Steihaug-CG steps that stay inside the
trust region and do not trigger the residual stopping test, and the Steihaug-CG run reaches
active iteration `j` with nonpositive curvature along the search direction, then `s_j` has
strictly smaller weighted norm than the returned negative-curvature boundary step, and the
returned step lies exactly on the weighted trust-region boundary. -/
public theorem step_lt_returned_and_eq_radius_of_negativeCurvature
    (A : SteihaugCGAlgorithm n) {j : ℕ}
    (hHistory : ∀ k : ℕ, k < j → A.continuingIteration k)
    (hInterior : ∀ k : ℕ, k < j → A.weightedNorm (A.step (k + 1)) < A.Δ)
    (_hResidual : ∀ k : ℕ, k < j → A.residualThreshold ≤ A.residualNorm (k + 1))
    (hActive : A.activeIteration j)
    (hNonpositiveCurvature :
      matrixQuadratic A.hessianApprox (A.searchDirection j) ≤ 0) :
    A.weightedNorm (A.step j) < A.weightedNorm A.returnedStep ∧
      A.weightedNorm A.returnedStep = A.Δ := by
  have hStepLtRadius : A.weightedNorm (A.step j) < A.Δ :=
    step_lt_radius_of_history A hHistory hInterior
  have hReturnedRadius :
      A.weightedNorm A.returnedStep = A.Δ := by
    -- The negative-curvature exit also returns the boundary point on the current ray.
    rw [A.negativeCurvatureReturnedStep j hActive hNonpositiveCurvature]
    exact A.negativeCurvatureBoundary j hActive hNonpositiveCurvature
  exact ⟨by simpa [hReturnedRadius] using hStepLtRadius, hReturnedRadius⟩

/-- For a symmetric Hessian approximation, the returned step has larger weighted norm than
the current iterate at any non-initial exit if all earlier iterations continued, stayed strictly
inside the trust region, and passed the residual stopping test. -/
public theorem weightedNorm_step_lt_returnedStep
    (A : SteihaugCGAlgorithm n) {j : ℕ}
    (hSymm : A.hessianApprox.IsSymm)
    (hHistory : ∀ k : ℕ, k < j → A.continuingIteration k)
    (hInterior : ∀ k : ℕ, k < j → A.weightedNorm (A.step (k + 1)) < A.Δ)
    (hResidual : ∀ k : ℕ, k < j → A.residualThreshold ≤ A.residualNorm (k + 1))
    (hTerminal : A.terminalStopAt j) :
    A.weightedNorm (A.step j) < A.weightedNorm A.returnedStep := by
  rcases hTerminal with hResidualStop | hBoundaryStop | hNegativeCurvature
  · rcases hResidualStop with ⟨hContinue, hInteriorStep, hResidualStop⟩
    exact (A.step_lt_returned_and_le_radius_of_residualStop hSymm hHistory hInterior hResidual
      hContinue hInteriorStep hResidualStop).1
  · rcases hBoundaryStop with ⟨hContinue, hOvershoot⟩
    exact (A.step_lt_returned_and_eq_radius_of_boundary hHistory hInterior hResidual hContinue
      hOvershoot).1
  · rcases hNegativeCurvature with ⟨hActive, hNonpositiveCurvature⟩
    exact (A.step_lt_returned_and_eq_radius_of_negativeCurvature hHistory hInterior hResidual
      hActive hNonpositiveCurvature).1

/-- If the Steihaug-CG algorithm terminates immediately by the initial residual test, then the
returned step is the zero step and therefore lies in the weighted trust region. -/
public theorem returnedStep_le_radius_of_initialStop
    (A : SteihaugCGAlgorithm n)
    (hInitialStop : A.initialResidualNorm < A.residualThreshold) :
    A.weightedNorm A.returnedStep ≤ A.Δ := by
  -- Immediate termination returns the initial step `s₀ = 0`.
  rw [A.initialStop hInitialStop, A.weightedNorm_step_zero]
  exact le_of_lt A.radiusPos

/-- The returned Steihaug-CG step is feasible for the weighted trust region when the run exits
by the initial residual test or by any of the three terminal branches at iteration `j`. -/
public theorem returnedStep_le_radius
    (A : SteihaugCGAlgorithm n) {j : ℕ}
    (hTerminal : A.initialOrTerminalStopAt j) :
    A.weightedNorm A.returnedStep ≤ A.Δ := by
  rcases hTerminal with hInitialStop | hTerminalStop
  · exact A.returnedStep_le_radius_of_initialStop hInitialStop
  · rcases hTerminalStop with hResidualStop | hBoundaryStop | hNegativeCurvature
    · rcases hResidualStop with ⟨hContinue, hInterior, hResidualStop⟩
      rw [A.residualStop j hContinue hInterior hResidualStop]
      exact le_of_lt hInterior
    · rcases hBoundaryStop with ⟨hContinue, hOvershoot⟩
      rw [A.boundaryReturnedStep j hContinue hOvershoot]
      simp [A.boundaryOnSphere j hContinue hOvershoot]
    · rcases hNegativeCurvature with ⟨hActive, hNonpositiveCurvature⟩
      rw [A.negativeCurvatureReturnedStep j hActive hNonpositiveCurvature]
      simp [A.negativeCurvatureBoundary j hActive hNonpositiveCurvature]

end SteihaugCGAlgorithm

end
