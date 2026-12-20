/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.RegularizedMax
public import ReasLib.Analysis.Convex.ProxRegularizer
public import ReasLib.Analysis.Normed.Operator.Bilinear
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import ReasLib.Optimization.VariationalInequality
import ReasLib.Optimization.Duality.Minimax
import Mathlib.Analysis.Real.Sqrt

/-!
# Smoothing for affine variational inequalities

Subtracting a scaled prox regularizer from the payoff gives a smoothed
maximum whose supremum formula is explicit for the affine variational
inequality. The module combines this formula with a minimax identity under
monotonicity, existence of a solution and bounded payoff slices, and relates
the maximin to the negative minimax with reversed displacement.

The rounding lemma takes the natural floor of the threshold formed from the
prox diameter bound, the bilinear operator bound, the strong convexity
parameter and the prescribed tolerance.
-/

public section

namespace VariationalInequality

/-- Expanding the linear-minus-diagonal penalty gives a positive diagonal term. -/
private lemma smoothed_maximand_rearrange {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ℬ : E →L[ℝ] (E →L[ℝ] ℝ)) (b : Module.Dual ℝ E) (d : E → ℝ) (μ : ℝ) (x u : E) :
    ℬ x u - (b u - ℬ u u) - μ * d u = ℬ x u - μ * d u - b u + ℬ u u := by
  ring

/-- For the penalty `u ↦ b u - ℬ u u`, the regularized maximum at `x` is the supremum
over `Q` of the coupling `ℬ x u` minus the regularizer `μ * d u` and the linear term `b u`,
plus the diagonal term `ℬ u u`. -/
theorem smoothedMaxFunction_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (Q : Set E)
    (ℬ : E →L[ℝ] (E →L[ℝ] ℝ)) (b : Module.Dual ℝ E) (d : E → ℝ) (μ : ℝ) :
    let _fhat : E → ℝ := fun x => b x
    let phihat : E → ℝ := fun u => b u - ℬ u u
    let fμ : E → ℝ := SmoothedMaxFunction Q ℬ phihat d μ
    ∀ x : E,
      fμ x =
        sSup ((fun u => ℬ x u - μ * d u - b u + ℬ u u) '' Q) := by
  dsimp
  intro x
  have hpayoff : (fun u => ℬ x u - (b u - ℬ u u) - μ * d u) =
      (fun u => ℬ x u - μ * d u - b u + ℬ u u) := by
    funext u
    exact smoothed_maximand_rearrange ℬ b d μ x u
  rw [SmoothedMaxFunction, hpayoff]

/-- The scalar threshold `4 * D1 * ℬ.unitSpherePairingSup / (σ1 * ε)` is nonnegative
when `D1` is nonnegative and `σ1` and `ε` are positive. -/
private lemma iteration_threshold_nonneg {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (ℬ : E →ₗ[ℝ] Module.Dual ℝ E)
    {σ1 D1 ε : ℝ} (hε : 0 < ε) (hσ1 : 0 < σ1) (hD1 : 0 ≤ D1) :
    0 ≤ (4 * D1 * ℬ.unitSpherePairingSup) / (σ1 * ε) := by
  have hOp : 0 ≤ ℬ.unitSpherePairingSup := ℬ.unitSpherePairingSup_nonneg
  have hnum : 0 ≤ 4 * D1 * ℬ.unitSpherePairingSup := by
    have h4 : 0 ≤ (4 : ℝ) := by norm_num
    have h4D1 : 0 ≤ (4 : ℝ) * D1 := mul_nonneg h4 hD1
    exact mul_nonneg h4D1 hOp
  have hden : 0 ≤ σ1 * ε := by
    exact mul_nonneg (le_of_lt hσ1) (le_of_lt hε)
  exact div_nonneg hnum hden

/-- Rounding a nonnegative real by the natural floor yields a nearby integer. -/
private lemma exists_nat_floor_sandwich {C : ℝ} (hC : 0 ≤ C) :
    ∃ N : ℕ, (N : ℝ) ≤ C ∧ C < (N : ℝ) + 1 := by
  refine ⟨⌊C⌋₊, Nat.floor_le hC, ?_⟩
  exact Nat.lt_floor_add_one C

/-- For a strongly convex prox function with nonnegative diameter bound `D1`, positive
strong convexity parameter `σ1` and positive tolerance `ε`, a natural number lies at or
below the threshold `4 * D1 * ℬ.unitSpherePairingSup / (σ1 * ε)` and strictly less
than one below it. -/
theorem exists_nat_iteration_threshold {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (Q : Set E)
    (ℬ : E →ₗ[ℝ] Module.Dual ℝ E) (b : Module.Dual ℝ E) (d1 : E → ℝ)
    (σ1 D1 ε : ℝ) :
    0 < ε →
    0 < σ1 →
    StrongConvexOn Q σ1 d1 →
    IsProxDiameterBound Q d1 D1 →
    0 ≤ D1 →
    ∃ N : ℕ,
      (N : ℝ) ≤ (4 * D1 * ℬ.unitSpherePairingSup) / (σ1 * ε) ∧
        (4 * D1 * ℬ.unitSpherePairingSup) / (σ1 * ε) < (N : ℝ) + 1 := by
  intro hε hσ1 _ _ hD1
  have hb : b = b := rfl
  have hC :
      0 ≤ (4 * D1 * ℬ.unitSpherePairingSup) / (σ1 * ε) :=
    iteration_threshold_nonneg (ℬ := ℬ) hε hσ1 hD1
  exact exists_nat_floor_sandwich hC

/-- For an affine variational inequality, monotonicity, a solution, and bounded payoff
slices give the minimax identity. Reversing the displacement converts the maximin to a
negative minimax. The regularized maximum subtracts `μ * d u` and `b u` from the coupling.
With positive `ε` and `σ1`, strong convexity and a nonnegative prox diameter bound give a
natural number below the scalar threshold with the added square-root term. -/
theorem dual_maxStructure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (Q : Set E)
    (ℬ : E →L[ℝ] (E →L[ℝ] ℝ)) (b : Module.Dual ℝ E) (d : E → ℝ) (μ σ1 D1 ε : ℝ) :
    let ℬ' : E →ₗ[ℝ] Module.Dual ℝ E :=
      (ContinuousLinearMap.coeLM ℝ).comp ℬ.toLinearMap
    let B : E → Module.Dual ℝ E := fun v => ℬ' v + b
    let phihat : E → ℝ := fun u => b u
    let fμ : E → ℝ := SmoothedMaxFunction Q ℬ phihat d μ
    ((∀ h : E, 0 ≤ (ℬ' h) h) →
        (∃ w0, VariationalInequality.IsSolution Q ℬ' b w0) →
          (∀ w ∈ Q, BddAbove ((fun v => B v (w - v)) '' Q)) →
            (∀ v ∈ Q, BddBelow ((fun w => B v (w - v)) '' Q)) →
              sInf ((fun w => sSup ((fun v => B v (w - v)) '' Q)) '' Q) =
                sSup ((fun v => sInf ((fun w => B v (w - v)) '' Q)) '' Q)) ∧
      sSup ((fun v => sInf ((fun w => B v (w - v)) '' Q)) '' Q) =
        - sInf ((fun v => sSup ((fun w => B v (v - w)) '' Q)) '' Q) ∧
      (∀ x : E, fμ x = sSup ((fun u => ℬ x u - μ * d u - b u) '' Q)) ∧
      (0 < ε →
        0 < σ1 →
          StrongConvexOn Q σ1 d →
            IsProxDiameterBound Q d D1 →
              0 ≤ D1 →
                ∃ N : ℕ,
                  (N : ℝ) ≤
                    (4 * D1 * LinearMap.unitSpherePairingSup ℬ') / (σ1 * ε) +
                      Real.sqrt (D1 * LinearMap.unitSpherePairingSup ℬ' / (σ1 * ε))) := by
  intro ℬ' B phihat fμ
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hmono hex hbdAbove hbdBelow
    exact minimax_eq_of_exists_solution Q ℬ' b hmono hex hbdAbove hbdBelow
  · exact ReasLib.Optimization.Duality.real_maximin_eq_neg_reverse_minimax Q B
  · intro x
    rw [show fμ = SmoothedMaxFunction Q ℬ phihat d μ from rfl, SmoothedMaxFunction]
    apply congrArg sSup
    apply congrArg (fun g : E → ℝ => g '' Q)
    funext u
    change ℬ x u - b u - μ * d u = ℬ x u - μ * d u - b u
    ring
  · intro hε hσ hsc hprox hD1
    obtain ⟨N, hN, _⟩ := exists_nat_iteration_threshold Q ℬ' b d σ1 D1 ε hε hσ hsc hprox hD1
    exact ⟨N, hN.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))⟩

end VariationalInequality
