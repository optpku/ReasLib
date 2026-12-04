/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Papers/SmoothMinimization_Nesterov_2004/README.md (Contributors).
-/

module

public import ReasLib.Optimization.Algorithms.AcceleratedGradient.ProxEstimateSequence
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Constrained proximal accelerated gradient -/

@[expose] public section

namespace ReasLib.Optimization

/-- A proximal accelerated trajectory on a closed feasible set starts at a normalized
prox-center. The objective is convex and differentiable at every feasible point
with `L`-Lipschitz derivative in the dual norm, and the prox-function is
`σ`-strongly convex, with `L, σ > 0`. Each `ySeq k` is the constrained quadratic
step at `xSeq k`, and the selected estimate point minimizes the objective formed
from `(L / σ) * d` and the affine models weighted by `(i + 1) / 2`. The next
iterate interpolates this minimizer and `ySeq k` with weights `2 / (k + 3)`
and `(k + 1) / (k + 3)`, respectively. -/
def IsProximalAcceleratedTrajectory {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Q : Set E) (f d : E → ℝ) (L σ : ℝ)
    (xSeq ySeq : ℕ → Q) : Prop :=
  IsClosed Q ∧
  ConvexOn ℝ Q f ∧
  (∀ x ∈ Q, DifferentiableAt ℝ f x) ∧
  0 < L ∧
  (∀ x ∈ Q, ∀ y ∈ Q,
      Module.Dual.unitSphereSup ((fderiv ℝ f x).toLinearMap - (fderiv ℝ f y).toLinearMap) ≤
        L * ‖x - y‖) ∧
  IsProxFunction Q d ∧ StrongConvexOn Q σ d ∧ 0 < σ ∧
  NesterovIsProxCenter Q d (xSeq 0) ∧
  ySeq 0 = linearizedQuadraticStep Q f L (xSeq 0) ∧
  (∀ k, ySeq k = linearizedQuadraticStep Q f L (xSeq k)) ∧
  (∀ k,
    IsMinOn
      (proxEstimateObjective Q f d L σ (fun i => ((i : ℝ) + 1) / 2) xSeq k)
      Q (proxEstimateMinimizer Q f d L σ (fun i => ((i : ℝ) + 1) / 2) xSeq k : E)) ∧
  (∀ k, (xSeq (k + 1) : E) =
    (2 / ((k : ℝ) + 3)) • (proxEstimateMinimizer Q f d L σ (fun i => ((i : ℝ) + 1) / 2) xSeq k : E) +
      (((k : ℝ) + 1) / ((k : ℝ) + 3)) • (ySeq k : E))

/-- The trajectory predicate expands to the smoothness and prox-center assumptions,
the quadratic steps, the selected-minimizer conditions, and the interpolation law. -/
theorem isProximalAcceleratedTrajectory_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Q : Set E) (f d : E → ℝ) (L σ : ℝ)
    (xSeq ySeq : ℕ → Q) :
    IsProximalAcceleratedTrajectory Q f d L σ xSeq ySeq ↔
      IsClosed Q ∧
      ConvexOn ℝ Q f ∧
      (∀ x ∈ Q, DifferentiableAt ℝ f x) ∧
      0 < L ∧
      (∀ x ∈ Q, ∀ y ∈ Q,
          Module.Dual.unitSphereSup ((fderiv ℝ f x).toLinearMap - (fderiv ℝ f y).toLinearMap) ≤
            L * ‖x - y‖) ∧
      IsProxFunction Q d ∧ StrongConvexOn Q σ d ∧ 0 < σ ∧
      NesterovIsProxCenter Q d (xSeq 0) ∧
      ySeq 0 = linearizedQuadraticStep Q f L (xSeq 0) ∧
      (∀ k, ySeq k = linearizedQuadraticStep Q f L (xSeq k)) ∧
      (∀ k,
        IsMinOn
          (proxEstimateObjective Q f d L σ (fun i => ((i : ℝ) + 1) / 2) xSeq k)
          Q (proxEstimateMinimizer Q f d L σ (fun i => ((i : ℝ) + 1) / 2) xSeq k : E)) ∧
      (∀ k, (xSeq (k + 1) : E) =
        (2 / ((k : ℝ) + 3)) • (proxEstimateMinimizer Q f d L σ (fun i => ((i : ℝ) + 1) / 2) xSeq k : E) +
          (((k : ℝ) + 1) / ((k : ℝ) + 3)) • (ySeq k : E)) :=
  Iff.rfl

/-- A proximal accelerated trajectory satisfies the proximal estimate bound at every
index for the weights `(k + 1) / 2`. -/
lemma IsProximalAcceleratedTrajectory.proxEstimateBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : Set E} {f d : E → ℝ} {L σ : ℝ}
    (xSeq ySeq : ℕ → Q) (hAlg : IsProximalAcceleratedTrajectory Q f d L σ xSeq ySeq) :
    ∀ k, ProxEstimateBound Q f d L σ (fun i => ((i : ℝ) + 1) / 2) xSeq ySeq k := by
  classical
  rcases (isProximalAcceleratedTrajectory_iff Q f d L σ xSeq ySeq).mp hAlg with
    ⟨hQ_closed, hf_convex, hf_diff, hL, hgrad_lipschitz, hprox, hconv, hσ, hx0, hy0,
      hy_all, hzk_min_all, hx_update_all⟩
  let α : ℕ → ℝ := fun i => ((i : ℝ) + 1) / 2
  have hAlpha :
      (∀ k, accumulatedWeights α k = ((k : ℝ) + 1) * ((k : ℝ) + 2) / 4) ∧
      (∀ k, weightCoefficient α k = 2 / ((k : ℝ) + 3)) ∧
      α 0 ∈ Set.Ioc (0 : ℝ) 1 ∧
      (∀ k, (α (k + 1)) ^ 2 ≤ accumulatedWeights α (k + 1)) := by
    simpa [α] using (half_succ_weight_schedule)
  have hτ_formula := hAlpha.2.1
  have hα0 := hAlpha.2.2.1
  have hα_sq := hAlpha.2.2.2
  have hα_pos : ∀ k, 0 < α k := by
    intro k
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.zero_le k)
    have hk1_pos : 0 < (k : ℝ) + 1 := by linarith
    have h2_pos : (0 : ℝ) < 2 := by norm_num
    simpa [α] using (div_pos hk1_pos h2_pos)
  have hQ_convex : Convex ℝ Q := hconv.1
  have hR0 :
      ProxEstimateBound Q f d L σ α xSeq ySeq 0 := by
    refine
      proxEstimateBound_zero (α := α) (hQ_closed := hQ_closed) (hQ_convex := hQ_convex)
        (hf_diff := hf_diff) (hL := hL) (hgrad_lipschitz := hgrad_lipschitz)
        (hconv := hconv) (hσ := hσ) (xSeq := xSeq) (ySeq := ySeq) (x0 := xSeq 0)
        (hx0 := hx0) (hα0 := hα0) (hxSeq0 := rfl) (hySeq0 := hy0)
  intro k
  induction k with
  | zero =>
      simpa [α] using hR0
  | succ k hk =>
      have hτ :
          weightCoefficient α k = 2 / ((k : ℝ) + 3) := hτ_formula k
      have hτ' :
          1 - weightCoefficient α k = ((k : ℝ) + 1) / ((k : ℝ) + 3) := by
        have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.zero_le k)
        have hk3_pos : 0 < (k : ℝ) + 3 := by linarith
        have hk3_ne : (k : ℝ) + 3 ≠ 0 := ne_of_gt hk3_pos
        calc
          1 - weightCoefficient α k = 1 - 2 / ((k : ℝ) + 3) := by
            simp [hτ]
          _ = ((k : ℝ) + 1) / ((k : ℝ) + 3) := by
            field_simp [hk3_ne]
            ring
      have hx_update :
          (xSeq (k + 1) : E) =
            (weightCoefficient α k) •
              (proxEstimateMinimizer Q f d L σ α xSeq k : E) +
              (1 - weightCoefficient α k) • (ySeq k : E) := by
        have hx := hx_update_all k
        rw [hτ', hτ]
        simpa [α] using hx
      have hy_update : ySeq (k + 1) = linearizedQuadraticStep Q f L (xSeq (k + 1)) := by
        simpa using hy_all (k + 1)
      have hzk_min :
          IsMinOn
            (proxEstimateObjective Q f d L σ α xSeq k)
            Q (proxEstimateMinimizer Q f d L σ α xSeq k : E) := by
        simpa [α, proxEstimateObjective] using hzk_min_all k
      exact
        proxEstimateBound_succ (α := α) (hQ_closed := hQ_closed) (hQ_convex := hQ_convex)
          (hf_convex := hf_convex) (hf_diff := hf_diff) (hL := hL)
          (hgrad_lipschitz := hgrad_lipschitz) (hconv := hconv) (hσ := hσ) (xSeq := xSeq)
          (ySeq := ySeq) (k := k) (hα_pos := hα_pos) (hα_sq := hα_sq) (hRk := hk)
          (hzk_min := hzk_min) (hx_update := hx_update) (hy_update := hy_update)

/-- At each index of a proximal accelerated trajectory, the objective value times
`(k + 1) * (k + 2) / 4` is bounded by the proximal estimate infimum. The objective
gap to any feasible minimizer `xstar` is at most
`4 * L * d xstar / (σ * (k + 1) * (k + 2))`. -/
theorem proximalAcceleratedTrajectory_rate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : Set E} {f d : E → ℝ} {L σ : ℝ}
    (xSeq ySeq : ℕ → Q) (hAlg : IsProximalAcceleratedTrajectory Q f d L σ xSeq ySeq) :
    (∀ k : ℕ,
      (((k : ℝ) + 1) * ((k : ℝ) + 2) / 4) * f (ySeq k) ≤
        proxEstimateValue Q f d L σ (fun i => ((i : ℝ) + 1) / 2) xSeq k) ∧
    (∀ xstar : E, xstar ∈ Q → (∀ y ∈ Q, f xstar ≤ f y) →
      ∀ k : ℕ,
        f (ySeq k) - f xstar ≤
          (4 * L * d xstar) / (σ * ((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
  classical
  have hRk_all :
      ∀ k, ProxEstimateBound Q f d L σ (fun i => ((i : ℝ) + 1) / 2) xSeq ySeq k :=
    IsProximalAcceleratedTrajectory.proxEstimateBound (xSeq := xSeq) (ySeq := ySeq) hAlg
  rcases (isProximalAcceleratedTrajectory_iff Q f d L σ xSeq ySeq).mp hAlg with
    ⟨hQ_closed, hf_convex, hf_diff, hL, hgrad_lipschitz, hprox, hconv, hσ, hx0, hy0,
      hy_all, hzk_min_all, hx_update_all⟩
  let α : ℕ → ℝ := fun i => ((i : ℝ) + 1) / 2
  have hAlpha :
      (∀ k, accumulatedWeights α k = ((k : ℝ) + 1) * ((k : ℝ) + 2) / 4) ∧
      (∀ k, weightCoefficient α k = 2 / ((k : ℝ) + 3)) ∧
      α 0 ∈ Set.Ioc (0 : ℝ) 1 ∧
      (∀ k, (α (k + 1)) ^ 2 ≤ accumulatedWeights α (k + 1)) := by
    simpa [α] using (half_succ_weight_schedule)
  have hA_formula := hAlpha.1
  have hα_pos : ∀ k, 0 < α k := by
    intro k
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.zero_le k)
    have hk1_pos : 0 < (k : ℝ) + 1 := by linarith
    have h2_pos : (0 : ℝ) < 2 := by norm_num
    simpa [α] using (div_pos hk1_pos h2_pos)
  have hQ_convex : Convex ℝ Q := hconv.1
  refine ⟨?_, ?_⟩
  · intro k
    have hRk := hRk_all k
    have hA_formula' :
        accumulatedWeights (fun i => ((i : ℝ) + 1) / 2) k =
          ((k : ℝ) + 1) * ((k : ℝ) + 2) / 4 := by
      simpa [α] using hA_formula k
    simpa [ProxEstimateBound, hA_formula'] using hRk
  · intro xstar hxstar hxstar_min k
    have hpsi_upper :
        proxEstimateValue Q f d L σ α xSeq k ≤ (L / σ) * d xstar + accumulatedWeights α k * f xstar := by
      have hzk_min :
          IsMinOn
            (proxEstimateObjective Q f d L σ α xSeq k)
            Q (proxEstimateMinimizer Q f d L σ α xSeq k : E) := by
        simpa [α, proxEstimateObjective] using hzk_min_all k
      exact
        proxEstimateValue_le_scaled_prox_add (α := α) (xSeq := xSeq) (k := k)
          (hQ_convex := hQ_convex) (hf_convex := hf_convex) (hf_diff := hf_diff)
          (hα_pos := hα_pos) (hzk_min := hzk_min) xstar hxstar
    have hA_pos : 0 < accumulatedWeights α k := by
      have hα_nonneg : ∀ i ∈ Finset.range (k + 1), 0 ≤ α i := by
        intro i hi
        exact le_of_lt (hα_pos i)
      have hmem : 0 ∈ Finset.range (k + 1) := by
        simp
      have hA_ge : α 0 ≤ accumulatedWeights α k := by
        simpa [accumulatedWeights] using (Finset.single_le_sum hα_nonneg hmem)
      exact lt_of_lt_of_le (hα_pos 0) hA_ge
    have hgap :=
      ProxEstimateBound.gap_le (α := α) (xSeq := xSeq) (ySeq := ySeq)
        (xstar := xstar) (k := k) (hA_pos := hA_pos) (hRk := hRk_all k)
        (hpsi := hpsi_upper)
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.zero_le k)
    have hk1_pos : 0 < (k : ℝ) + 1 := by linarith
    have hk2_pos : 0 < (k : ℝ) + 2 := by linarith
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := ne_of_gt hk1_pos
    have hk2_ne : (k : ℝ) + 2 ≠ 0 := ne_of_gt hk2_pos
    have hσ_ne : (σ : ℝ) ≠ 0 := ne_of_gt hσ
    have hrewrite :
        (L / σ) * d xstar / accumulatedWeights α k =
          (4 * L * d xstar) / (σ * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
      calc
        (L / σ) * d xstar / accumulatedWeights α k =
            (L / σ) * d xstar / (((k : ℝ) + 1) * ((k : ℝ) + 2) / 4) := by
          simp [hA_formula k]
        _ = (4 * L * d xstar) / (σ * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
          field_simp [hσ_ne, hk1_ne, hk2_ne]
    simpa [hrewrite] using hgap

end ReasLib.Optimization
