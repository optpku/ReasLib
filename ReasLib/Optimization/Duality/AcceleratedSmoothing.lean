/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Duality.SmoothedLinearization
public import ReasLib.Optimization.Problems.StructuredObjective
import ReasLib.Analysis.Convex.RegularizedMax.Approximation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Primal-dual gap bounds for accelerated smoothing

A strongly convex dual prox penalty smooths the maximum in the primal
objective. Given an upper bound on the smoothed value at a primal point by
a linearly weighted tangent model plus a primal prox term, the theorem uses
the same weights to average the selected dual maximizers.

With the prescribed smoothing parameter, the unsmoothed primal-dual gap at
this pair is nonnegative and bounded by the sum of a coupling term of order
`1 / (N + 1)` and a primal offset term of order `1 / (N + 1)^2`. The theorem
also gives a sufficient iteration count for a prescribed positive gap tolerance.
-/

open scoped BigOperators

namespace ReasLib.Optimization.Duality

/-- Suppose the smoothed primal value at `y` is bounded at every feasible test point by the
normalized weighted sum of the tangents at `xSeq 0, …, xSeq N` plus the primal prox budget.
For a convex differentiable primal offset on an open domain and a nonnegative strongly convex
dual prox function, compare `y` with the feasible weighted average `hatu` of the selected
regularized dual maximizers. At the prescribed positive smoothing parameter, the unsmoothed
primal-dual gap is nonnegative and bounded by an inverse-linear coupling term and an
inverse-quadratic offset term in `N + 1`. The stated iteration threshold gives gap at most `ε`. -/
public theorem acceleratedSmoothingGap_of_weightedModel {E1 E2 : Type*}
    [NormedAddCommGroup E1] [NormedSpace ℝ E1] [FiniteDimensional ℝ E1]
    [NormedAddCommGroup E2] [NormedSpace ℝ E2] [FiniteDimensional ℝ E2]
    (Q1 : Set E1) (Q2 : Set E2) (A : E1 →L[ℝ] StrongDual ℝ E2)
    (fhat : E1 → ℝ) (phihat d2 : E2 → ℝ) (σ1 σ2 M D1 μ : ℝ)
    (xSeq : ℕ → Q1) (y : Q1) (N : ℕ) (uμ : E1 → E2) (hatu : Q2)
    (hμ_def : μ = (2 * ‖A‖ / ((N : ℝ) + 1)) * Real.sqrt (D1 / (σ1 * σ2 * sSup (d2 '' Q2))))
    (hσ1 : 0 < σ1) (hσ2 : 0 < σ2) (hμ : 0 < μ) (hM : 0 ≤ M) (hD1 : 0 ≤ D1)
    (hQ1_open : IsOpen Q1) (hfhat_convex : ConvexOn ℝ Q1 fhat)
    (hfhat_diff : DifferentiableOn ℝ fhat Q1) (hphihat_convex : ConvexOn ℝ Q2 phihat)
    (hconv2 : StrongConvexOn Q2 σ2 d2) (hd2_nonneg : ∀ u ∈ Q2, 0 ≤ d2 u)
    (hbd0 : ∀ x, BddAbove ((fun u => A x u - phihat u) '' Q2))
    (hbd_d2 : BddAbove (d2 '' Q2))
    (hbdBelow : ∀ u, BddBelow ((fun x => A x u + fhat x) '' Q1))
    (hmax : ∀ x, uμ x ∈ smoothedPrimalObjectiveArgmax A Q2 phihat d2 μ x)
    (hhatudef : (hatu : E2) =
      ∑ i ∈ Finset.range (N + 1), linearAverageWeight N i • uμ (xSeq i : E1))
    (hmodel :
      let b := smoothedPrimalObjective A Q2 fhat phihat d2 μ
      let L := M + (1 / (μ * σ2)) * ‖A‖ ^ 2
      ∀ x ∈ Q1,
        b y ≤ 4 * L * D1 / (σ1 * (((N : ℝ) + 1) * ((N : ℝ) + 2))) +
          (2 / (((N : ℝ) + 1) * ((N : ℝ) + 2))) *
            ∑ i ∈ Finset.range (N + 1),
              ((i : ℝ) + 1) * (b (xSeq i) + fderiv ℝ b (xSeq i) (x - xSeq i))) :
    let D2 := sSup (d2 '' Q2)
    let f := fun x => fhat x + sSup ((fun u => A x u - phihat u) '' Q2)
    let φ := AdjointFormPotential Q1 Q2 A fhat phihat
    0 ≤ f y - φ hatu ∧
      f y - φ hatu ≤ (4 * ‖A‖ / ((N : ℝ) + 1)) * Real.sqrt (D1 * D2 / (σ1 * σ2)) +
        (4 * M * D1) / (σ1 * ((N : ℝ) + 1) ^ (2 : ℕ)) ∧
      ∀ ε > 0,
        (N : ℝ) ≥ (4 * ‖A‖ / ε) * Real.sqrt (D1 * D2 / (σ1 * σ2)) +
          2 * Real.sqrt (M * D1 / (σ1 * ε)) →
        f y - φ hatu ≤ ε := by
  intro D2 f φ
  let b := smoothedPrimalObjective A Q2 fhat phihat d2 μ
  let K : ℝ := (1 / (μ * σ2)) * ‖A‖ ^ 2
  let denom : ℝ := ((N : ℝ) + 1) * ((N : ℝ) + 2)
  let budget : ℝ := 4 * (M + K) * D1 / (σ1 * denom)
  let S := (fun x => A x hatu + fhat x) '' Q1
  have hdenom : 0 < denom := by dsimp [denom]; positivity
  have hD2 : 0 ≤ D2 := by
    apply Real.sSup_nonneg
    rintro _ ⟨u, hu, rfl⟩
    exact hd2_nonneg u hu
  have hgap_nonneg : 0 ≤ f y - φ hatu := by
    let F : E1 → E2 → ℝ := fun x u => A x u + fhat x - phihat u
    let T := (fun u => A (y : E1) u - phihat u) '' Q2
    let e := OrderIso.addRight (-phihat hatu)
    let e' := OrderIso.addRight (fhat y)
    have hS : (fun x => F x hatu) '' Q1 = e '' S := by
      rw [Set.image_image]
      congr 1
    have hT : F y '' Q2 = e' '' T := by
      rw [Set.image_image]
      congr 1
      funext u
      change A (y : E1) u + fhat y - phihat u = A y u - phihat u + fhat y
      ring
    have hs : BddBelow S := hbdBelow hatu
    have ht : BddAbove T := hbd0 y
    have hs' : BddBelow ((fun x => F x hatu) '' Q1) := by
      rw [hS]
      obtain ⟨a, ha⟩ := hs
      refine ⟨e a, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      exact e.monotone (ha hv)
    have ht' : BddAbove (F y '' Q2) := by
      rw [hT]
      obtain ⟨a, ha⟩ := ht
      refine ⟨e' a, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      exact e'.monotone (ha hv)
    have h := sInf_slice_le_sSup_slice F y.property hatu.property hs' ht'
    rw [hS, hT, ← e.map_csInf' (show S.Nonempty from ⟨_, y, y.property, rfl⟩) hs,
      ← e'.map_csSup' (show T.Nonempty from ⟨_, hatu, hatu.property, rfl⟩) ht] at h
    change sInf S + -phihat hatu ≤ sSup T + fhat y at h
    change 0 ≤ fhat y + sSup T - (-phihat hatu + sInf S)
    linarith
  have hsmoothed : f y ≤ b y + μ * D2 := by
    have hzero : smoothedPrimalObjectiveMaximand A phihat d2 0 (y : E1) =
        (fun u => A (y : E1) u - phihat u) := by
      funext u
      rw [smoothedPrimalObjectiveMaximand, zero_mul, sub_zero]
    simpa only [smoothedPrimalObjective_apply, hzero, f, b, D2] using
      (smoothedPrimalObjective_zero_le_add_proxSup A Q2 fhat phihat d2 μ hμ.le hd2_nonneg
        y (hbd0 y) hbd_d2)
  have hmodel_inf : b y + phihat hatu - budget ≤ sInf S := by
    apply le_csInf (show S.Nonempty from ⟨_, y, y.property, rfl⟩)
    rintro _ ⟨x, hx, rfl⟩
    have hsum := weightedLinearization_le_of_argmax Q1 Q2 A fhat phihat d2 μ σ2
      uμ xSeq N hatu hhatudef hQ1_open hfhat_convex.1 hfhat_convex hfhat_diff hphihat_convex
      hμ hσ2 hconv2 hd2_nonneg hmax x hx
    change _ ≤ denom / 2 * (fhat x + A x hatu - phihat hatu) at hsum
    have hscaled := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 / denom by positivity)
    have hcoef : 2 / denom * (denom / 2) = 1 := by field_simp [hdenom.ne']
    rw [← mul_assoc, hcoef, one_mul] at hscaled
    have hrate := hmodel x hx
    change b y ≤ budget + (2 / denom) *
      ∑ i ∈ Finset.range (N + 1),
        ((i : ℝ) + 1) * (b (xSeq i) + fderiv ℝ b (xSeq i) (x - xSeq i)) at hrate
    exact (show b y + phihat hatu - budget ≤ A x hatu + fhat x by
      linarith [hrate.trans (add_le_add_right hscaled budget)])
  have hgap : f y - φ hatu ≤ μ * D2 + budget := by
    change f y - (-phihat hatu + sInf S) ≤ _
    linarith
  have hsmoothing := linearSmoothingGap_le D1 D2 σ1 σ2 μ N ‖A‖
    hμ_def hD1 hD2 hσ1 hσ2 (norm_nonneg A)
  rw [mul_assoc σ1, mul_assoc (4 : ℝ)] at hsmoothing
  change μ * D2 + (4 * K * D1) / (σ1 * denom) ≤ _ at hsmoothing
  have hMterm : 4 * M * D1 / (σ1 * denom) ≤
      4 * M * D1 / (σ1 * ((N : ℝ) + 1) ^ (2 : ℕ)) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    apply mul_le_mul_of_nonneg_left _ hσ1.le
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hbudget : budget = (4 * M * D1) / (σ1 * denom) + (4 * K * D1) / (σ1 * denom) := by
    dsimp only [budget]
    ring
  rw [hbudget] at hgap
  have hbound : f y - φ hatu ≤
      (4 * ‖A‖ / ((N : ℝ) + 1)) * Real.sqrt (D1 * D2 / (σ1 * σ2)) +
        4 * M * D1 / (σ1 * ((N : ℝ) + 1) ^ (2 : ℕ)) := by
    linarith
  refine ⟨hgap_nonneg, hbound, ?_⟩
  intro ε hε hN
  let a := 4 * ‖A‖ * Real.sqrt (D1 * D2 / (σ1 * σ2))
  let c := 4 * M * D1 / σ1
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hcoupling : (4 * ‖A‖ / ε) * Real.sqrt (D1 * D2 / (σ1 * σ2)) = a / ε := by
    exact div_mul_eq_mul_div _ _ _
  have hoffset : Real.sqrt (c / ε) = 2 * Real.sqrt (M * D1 / (σ1 * ε)) := by
    have hcε : c / ε = 4 * (M * D1 / (σ1 * ε)) := by dsimp [c]; ring
    have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
      simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using
        (Real.sqrt_mul_self (x := (2 : ℝ)) (by norm_num))
    rw [hcε, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]
  rw [hcoupling, ← hoffset] at hN
  have hN' : (N : ℝ) + 1 ≥ a / ε + Real.sqrt (c / ε) := by linarith
  apply hbound.trans
  simpa only [a, c, div_mul_eq_mul_div, div_div] using
    inverseRate_le_of_iteration_bound hε ha hc hN'

end ReasLib.Optimization.Duality
