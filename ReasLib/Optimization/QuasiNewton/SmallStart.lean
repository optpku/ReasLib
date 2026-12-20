/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.QuasiNewton.LocalConvergence
public import ReasLib.Optimization.QuasiNewton.Iteration
public import ReasLib.Optimization.QuasiNewton.Superlinear
public import ReasLib.Topology.Sequences
import ReasLib.Analysis.Series.Dissipation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import ReasLib.Analysis.Normed.Operator.Inverse
import ReasLib.Analysis.Convergence.RRate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local convergence of quasi-Newton methods from nearby starts

For a Euclidean equation `F(x) = 0`, additive update bounds or bounds
controlled by the larger of two successive iterate errors give
neighborhoods of the zero and its derivative or inverse derivative.
Every start in these neighborhoods admits a well-defined trajectory, and
all such trajectories converge linearly. If the corresponding
approximation errors have a subsequence tending to zero, the trajectory
converges Q-superlinearly.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 5.
-/

public section

noncomputable section

open Filter

namespace QuasiNewton

variable {n : ℕ}

/-- A uniform inverse bound and a uniform Jacobian-error
bound turn the one-step quasi-Newton estimate into the fixed half-rate contraction
`‖xₖ₊₁ - x*‖ ≤ ε * (1 / 2)^(k + 1)`. -/
private lemma halfRateNextError_of_uniformBounds
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {x : EuclideanSpace ℝ (Fin n)} {B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {ξ ε δ : ℝ} {k : ℕ}
    (hx : x ∈ D)
    (hB : B.IsInvertible)
    (hinv : ‖B.inverse‖ ≤ ξ)
    (hBclose : ‖B - fderiv ℝ F hF.xStar‖ ≤ 2 * δ)
    (hxerr : ‖x - hF.xStar‖ ≤ ε * (1 / 2 : ℝ) ^ k)
    (hcontract : ξ * (max hF.gamma 0 * ε + 2 * δ) ≤ 1 / 2) :
    ‖quasiNewtonNextIterate F x B - hF.xStar‖ ≤ ε * (1 / 2 : ℝ) ^ (k + 1) := by
  have hξ_nonneg : 0 ≤ ξ := by
    exact le_trans (norm_nonneg _) hinv
  have hδ_nonneg : 0 ≤ δ := by
    nlinarith [norm_nonneg (B - fderiv ℝ F hF.xStar), hBclose]
  have hεpow_nonneg : 0 ≤ ε * (1 / 2 : ℝ) ^ k := by
    exact le_trans (norm_nonneg _) hxerr
  have hpow_pos : 0 < (1 / 2 : ℝ) ^ k := by
    positivity
  have hε_nonneg : 0 ≤ ε := by
    nlinarith
  have hpow_le_one : (1 / 2 : ℝ) ^ k ≤ 1 := by
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hγ_nonneg : 0 ≤ max hF.gamma 0 := by
    simp
  have hstep :=
    nextError_le hF hx hB
  have hinner :
      (max hF.gamma 0 * ‖x - hF.xStar‖ + ‖B - fderiv ℝ F hF.xStar‖) * ‖x - hF.xStar‖ ≤
        (max hF.gamma 0 * (ε * (1 / 2 : ℝ) ^ k) + 2 * δ) * (ε * (1 / 2 : ℝ) ^ k) := by
    gcongr
  have hεpow_le_ε : ε * (1 / 2 : ℝ) ^ k ≤ ε := by
    exact mul_le_of_le_one_right hε_nonneg hpow_le_one
  have hcoeff :
      max hF.gamma 0 * (ε * (1 / 2 : ℝ) ^ k) + 2 * δ ≤ max hF.gamma 0 * ε + 2 * δ := by
    nlinarith
  -- Apply the one-step estimate, then isolate the common contraction coefficient.
  calc
    ‖quasiNewtonNextIterate F x B - hF.xStar‖
        ≤ ‖B.inverse‖ *
            ((max hF.gamma 0 * ‖x - hF.xStar‖ + ‖B - fderiv ℝ F hF.xStar‖) *
              ‖x - hF.xStar‖) := hstep
    _ ≤ ξ * ((max hF.gamma 0 * (ε * (1 / 2 : ℝ) ^ k) + 2 * δ) * (ε * (1 / 2 : ℝ) ^ k)) := by
          exact mul_le_mul hinv hinner (by positivity) hξ_nonneg
    _ ≤ ξ * ((max hF.gamma 0 * ε + 2 * δ) * (ε * (1 / 2 : ℝ) ^ k)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoeff hεpow_nonneg) hξ_nonneg
    _ = (ξ * (max hF.gamma 0 * ε + 2 * δ)) * (ε * (1 / 2 : ℝ) ^ k) := by
          ring
    _ ≤ (1 / 2 : ℝ) * (ε * (1 / 2 : ℝ) ^ k) := by
          exact mul_le_mul_of_nonneg_right hcontract hεpow_nonneg
    _ = ε * (1 / 2 : ℝ) ^ (k + 1) := by
          rw [pow_succ']
          ring

/-- Under the additive update inequality, a raw
quasi-Newton orbit satisfies the uniform domain, iterate, and Jacobian-error bounds needed for
the dyadic half-rate argument. -/
private lemma additiveUpdateOrbitInvariants
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {domU : Set (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))} {U : JacobianUpdateFunction (EuclideanSpace ℝ (Fin n))}
    {γu ρD ρ ξ ε δ : ℝ}
    (hball : Metric.ball hF.xStar ρD ⊆ D)
    (hε_pos : 0 < ε)
    (hε_lt_ρD : ε < ρD)
    (hinverse : ∀ ⦃B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)⦄, ‖B - fderiv ℝ F hF.xStar‖ < ρ → ‖B.inverse‖ ≤ ξ)
    (hadd :
      ∀ x B Bnext,
        (x, B) ∈ domU →
        B.IsInvertible →
        Bnext ∈ U x B →
          ‖Bnext - fderiv ℝ F hF.xStar‖ ≤
            ‖B - fderiv ℝ F hF.xStar‖ +
              (γu / 2) * (‖quasiNewtonNextIterate F x B - hF.xStar‖ + ‖x - hF.xStar‖))
    (h2δ_lt_ρ : 2 * δ < ρ)
    (hγuε : 3 * max γu 0 * ε ≤ 2 * δ)
    (hcontract : ξ * (max hF.gamma 0 * ε + 2 * δ) ≤ 1 / 2)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hx0 : ‖x 0 - hF.xStar‖ ≤ ε)
    (hB0 : ‖B 0 - fderiv ℝ F hF.xStar‖ ≤ δ)
    (hinDom : ∀ k : ℕ, (x k, B k) ∈ domU)
    (hInv : ∀ k : ℕ, (B k).IsInvertible)
    (hStep : ∀ k : ℕ, x (k + 1) = quasiNewtonNextIterate F (x k) (B k))
    (hUpd : ∀ k : ℕ, B (k + 1) ∈ U (x k) (B k)) :
    ∀ k : ℕ,
      x k ∈ D ∧
        ‖x k - hF.xStar‖ ≤ ε * (1 / 2 : ℝ) ^ k ∧
          ‖B k - fderiv ℝ F hF.xStar‖ ≤ 2 * δ - δ * (1 / 2 : ℝ) ^ k := by
  have hδ_nonneg : 0 ≤ δ := by
    nlinarith [norm_nonneg (B 0 - fderiv ℝ F hF.xStar), hB0]
  intro k
  induction k with
  | zero =>
      -- The initial state is small enough to lie in the domain ball and satisfy the dyadic bound.
      refine ⟨?_, ?_, ?_⟩
      · apply hball
        simpa [Metric.mem_ball, dist_eq_norm] using lt_of_le_of_lt hx0 hε_lt_ρD
      · simpa using hx0
      · have hδ_eq : 2 * δ - δ = δ := by ring
        simpa [hδ_eq] using hB0
  | succ k hk =>
      rcases hk with ⟨hxkD, hxk, hBk⟩
      have hpow_nonneg : 0 ≤ (1 / 2 : ℝ) ^ k := by
        positivity
      have hBk_two_delta : ‖B k - fderiv ℝ F hF.xStar‖ ≤ 2 * δ := by
        nlinarith
      have hBk_lt_ρ : ‖B k - fderiv ℝ F hF.xStar‖ < ρ := by
        exact lt_of_le_of_lt hBk_two_delta h2δ_lt_ρ
      have hInvBound : ‖(B k).inverse‖ ≤ ξ := hinverse hBk_lt_ρ
      have hnext_raw :
          ‖quasiNewtonNextIterate F (x k) (B k) - hF.xStar‖ ≤
            ε * (1 / 2 : ℝ) ^ (k + 1) := by
        -- The current iterate and Jacobian approximation fit the uniform contraction lemma.
        exact
          halfRateNextError_of_uniformBounds hF hxkD (hInv k) hInvBound hBk_two_delta hxk
            hcontract
      have hnext :
          ‖x (k + 1) - hF.xStar‖ ≤ ε * (1 / 2 : ℝ) ^ (k + 1) := by
        simpa [hStep k] using hnext_raw
      have hpow_lt_one : (1 / 2 : ℝ) ^ (k + 1) < 1 := by
        exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero _)
      have hxnext_lt_ρD : ‖x (k + 1) - hF.xStar‖ < ρD := by
        calc
          ‖x (k + 1) - hF.xStar‖ ≤ ε * (1 / 2 : ℝ) ^ (k + 1) := hnext
          _ < ε := mul_lt_of_lt_one_right hε_pos hpow_lt_one
          _ < ρD := hε_lt_ρD
      have hxnextD : x (k + 1) ∈ D := by
        apply hball
        simpa [Metric.mem_ball, dist_eq_norm] using hxnext_lt_ρD
      have hγu_scaled :
          (γu / 2) * (‖quasiNewtonNextIterate F (x k) (B k) - hF.xStar‖ + ‖x k - hF.xStar‖) ≤
            (max γu 0 / 2) *
              (‖quasiNewtonNextIterate F (x k) (B k) - hF.xStar‖ + ‖x k - hF.xStar‖) := by
        have hsum_nonneg :
            0 ≤
              ‖quasiNewtonNextIterate F (x k) (B k) - hF.xStar‖ + ‖x k - hF.xStar‖ := by
          positivity
        have hcoef : γu / 2 ≤ max γu 0 / 2 := by
          nlinarith [le_max_left γu 0]
        exact mul_le_mul_of_nonneg_right hcoef hsum_nonneg
      have hBk_succ_raw :
          ‖B (k + 1) - fderiv ℝ F hF.xStar‖ ≤
            ‖B k - fderiv ℝ F hF.xStar‖ +
              (max γu 0 / 2) *
                (‖quasiNewtonNextIterate F (x k) (B k) - hF.xStar‖ + ‖x k - hF.xStar‖) := by
        exact le_trans (hadd (x k) (B k) (B (k + 1)) (hinDom k) (hInv k) (hUpd k)) <|
          add_le_add_right hγu_scaled _
      have hγuε_quarter : (3 * max γu 0 * ε) / 4 ≤ δ / 2 := by
        nlinarith
      have hBk_succ :
          ‖B (k + 1) - fderiv ℝ F hF.xStar‖ ≤
            2 * δ - δ * (1 / 2 : ℝ) ^ (k + 1) := by
        -- The additive update contributes at most one more dyadic Jacobian increment.
        calc
          ‖B (k + 1) - fderiv ℝ F hF.xStar‖
              ≤ ‖B k - fderiv ℝ F hF.xStar‖ +
                  (max γu 0 / 2) *
                    (‖quasiNewtonNextIterate F (x k) (B k) - hF.xStar‖ + ‖x k - hF.xStar‖) :=
                hBk_succ_raw
          _ ≤ (2 * δ - δ * (1 / 2 : ℝ) ^ k) +
                (max γu 0 / 2) * (ε * (1 / 2 : ℝ) ^ (k + 1) + ε * (1 / 2 : ℝ) ^ k) := by
                gcongr
          _ = (2 * δ - δ * (1 / 2 : ℝ) ^ k) +
                ((3 * max γu 0 * ε) / 4) * (1 / 2 : ℝ) ^ k := by
                rw [pow_succ']
                ring
          _ ≤ (2 * δ - δ * (1 / 2 : ℝ) ^ k) + (δ / 2) * (1 / 2 : ℝ) ^ k := by
                exact add_le_add_right (mul_le_mul_of_nonneg_right hγuε_quarter hpow_nonneg) _
          _ = 2 * δ - δ * (1 / 2 : ℝ) ^ (k + 1) := by
                rw [pow_succ']
                ring
      exact ⟨hxnextD, hnext, hBk_succ⟩

/-- Under the `σ`-controlled update inequality, a
raw quasi-Newton orbit satisfies the same dyadic iterate and Jacobian-error bounds as in the
additive branch. -/
private lemma sigmaUpdateOrbitInvariants
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {domU : Set (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))} {U : JacobianUpdateFunction (EuclideanSpace ℝ (Fin n))}
    {α1 α2 ρD ρ ξ ε δ : ℝ}
    (hball : Metric.ball hF.xStar ρD ⊆ D)
    (hε_pos : 0 < ε)
    (hε_lt_ρD : ε < ρD)
    (hinverse : ∀ ⦃B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)⦄, ‖B - fderiv ℝ F hF.xStar‖ < ρ → ‖B.inverse‖ ≤ ξ)
    (hsigma :
      ∀ x B Bnext,
        (x, B) ∈ domU →
        B.IsInvertible →
        Bnext ∈ U x B →
          ‖Bnext - fderiv ℝ F hF.xStar‖ ≤
            (1 + α1 * quasiNewtonSigma F hF.xStar x B) * ‖B - fderiv ℝ F hF.xStar‖ +
              α2 * quasiNewtonSigma F hF.xStar x B)
    (h2δ_lt_ρ : 2 * δ < ρ)
    (hαεδ : 2 * (2 * max α1 0 * δ + max α2 0) * ε ≤ δ)
    (hcontract : ξ * (max hF.gamma 0 * ε + 2 * δ) ≤ 1 / 2)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hx0 : ‖x 0 - hF.xStar‖ ≤ ε)
    (hB0 : ‖B 0 - fderiv ℝ F hF.xStar‖ ≤ δ)
    (hinDom : ∀ k : ℕ, (x k, B k) ∈ domU)
    (hInv : ∀ k : ℕ, (B k).IsInvertible)
    (hStep : ∀ k : ℕ, x (k + 1) = quasiNewtonNextIterate F (x k) (B k))
    (hUpd : ∀ k : ℕ, B (k + 1) ∈ U (x k) (B k)) :
    ∀ k : ℕ,
      x k ∈ D ∧
        ‖x k - hF.xStar‖ ≤ ε * (1 / 2 : ℝ) ^ k ∧
          ‖B k - fderiv ℝ F hF.xStar‖ ≤ 2 * δ - δ * (1 / 2 : ℝ) ^ k := by
  have hδ_nonneg : 0 ≤ δ := by
    nlinarith [norm_nonneg (B 0 - fderiv ℝ F hF.xStar), hB0]
  intro k
  induction k with
  | zero =>
      -- The initial state already satisfies the claimed dyadic bounds.
      refine ⟨?_, ?_, ?_⟩
      · apply hball
        simpa [Metric.mem_ball, dist_eq_norm] using lt_of_le_of_lt hx0 hε_lt_ρD
      · simpa using hx0
      · have hδ_eq : 2 * δ - δ = δ := by ring
        simpa [hδ_eq] using hB0
  | succ k hk =>
      rcases hk with ⟨hxkD, hxk, hBk⟩
      have hpow_nonneg : 0 ≤ (1 / 2 : ℝ) ^ k := by
        positivity
      have hBk_two_delta : ‖B k - fderiv ℝ F hF.xStar‖ ≤ 2 * δ := by
        nlinarith
      have hBk_lt_ρ : ‖B k - fderiv ℝ F hF.xStar‖ < ρ := by
        exact lt_of_le_of_lt hBk_two_delta h2δ_lt_ρ
      have hInvBound : ‖(B k).inverse‖ ≤ ξ := hinverse hBk_lt_ρ
      have hnext_raw :
          ‖quasiNewtonNextIterate F (x k) (B k) - hF.xStar‖ ≤
            ε * (1 / 2 : ℝ) ^ (k + 1) := by
        -- Reuse the common half-rate contraction once the Jacobian error is uniformly bounded.
        exact
          halfRateNextError_of_uniformBounds hF hxkD (hInv k) hInvBound hBk_two_delta hxk
            hcontract
      have hnext :
          ‖x (k + 1) - hF.xStar‖ ≤ ε * (1 / 2 : ℝ) ^ (k + 1) := by
        simpa [hStep k] using hnext_raw
      have hpow_lt_one : (1 / 2 : ℝ) ^ (k + 1) < 1 := by
        exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero _)
      have hxnext_lt_ρD : ‖x (k + 1) - hF.xStar‖ < ρD := by
        calc
          ‖x (k + 1) - hF.xStar‖ ≤ ε * (1 / 2 : ℝ) ^ (k + 1) := hnext
          _ < ε := mul_lt_of_lt_one_right hε_pos hpow_lt_one
          _ < ρD := hε_lt_ρD
      have hxnextD : x (k + 1) ∈ D := by
        apply hball
        simpa [Metric.mem_ball, dist_eq_norm] using hxnext_lt_ρD
      have hσ_bound :
          quasiNewtonSigma F hF.xStar (x k) (B k) ≤ ε * (1 / 2 : ℝ) ^ k := by
        unfold quasiNewtonSigma
        apply max_le_iff.mpr
        constructor
        · exact hxk
        · calc
            ‖quasiNewtonNextIterate F (x k) (B k) - hF.xStar‖
                ≤ ε * (1 / 2 : ℝ) ^ (k + 1) := hnext_raw
            _ ≤ ε * (1 / 2 : ℝ) ^ k := by
                  rw [pow_succ']
                  nlinarith
      have hσ_nonneg : 0 ≤ quasiNewtonSigma F hF.xStar (x k) (B k) := by
        simp [quasiNewtonSigma]
      have hα1_scaled :
          α1 * quasiNewtonSigma F hF.xStar (x k) (B k) ≤
            max α1 0 * quasiNewtonSigma F hF.xStar (x k) (B k) := by
        exact mul_le_mul_of_nonneg_right (by exact le_max_left _ _) hσ_nonneg
      have hα2_scaled :
          α2 * quasiNewtonSigma F hF.xStar (x k) (B k) ≤
            max α2 0 * quasiNewtonSigma F hF.xStar (x k) (B k) := by
        exact mul_le_mul_of_nonneg_right (by exact le_max_left _ _) hσ_nonneg
      have hBk_succ_raw :
          ‖B (k + 1) - fderiv ℝ F hF.xStar‖ ≤
            (1 + max α1 0 * quasiNewtonSigma F hF.xStar (x k) (B k)) *
                ‖B k - fderiv ℝ F hF.xStar‖ +
              max α2 0 * quasiNewtonSigma F hF.xStar (x k) (B k) := by
        have hraw := hsigma (x k) (B k) (B (k + 1)) (hinDom k) (hInv k) (hUpd k)
        have hmul :
            (1 + α1 * quasiNewtonSigma F hF.xStar (x k) (B k)) *
                ‖B k - fderiv ℝ F hF.xStar‖ ≤
              (1 + max α1 0 * quasiNewtonSigma F hF.xStar (x k) (B k)) *
                ‖B k - fderiv ℝ F hF.xStar‖ := by
          exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
        linarith
      have hαεδ_half : (2 * max α1 0 * δ + max α2 0) * ε ≤ δ / 2 := by
        nlinarith
      have hαincrement :
          (2 * max α1 0 * δ + max α2 0) * (ε * (1 / 2 : ℝ) ^ k) ≤
            (δ / 2) * (1 / 2 : ℝ) ^ k := by
        calc
          (2 * max α1 0 * δ + max α2 0) * (ε * (1 / 2 : ℝ) ^ k)
              = ((2 * max α1 0 * δ + max α2 0) * ε) * (1 / 2 : ℝ) ^ k := by
                  ring
          _ ≤ (δ / 2) * (1 / 2 : ℝ) ^ k := by
                exact mul_le_mul_of_nonneg_right hαεδ_half hpow_nonneg
      have hBk_succ :
          ‖B (k + 1) - fderiv ℝ F hF.xStar‖ ≤
            2 * δ - δ * (1 / 2 : ℝ) ^ (k + 1) := by
        -- The `σ`-term is controlled by the current dyadic iterate bound, so the Jacobian error
        -- gains the same one-step dyadic increment as in the additive branch.
        calc
          ‖B (k + 1) - fderiv ℝ F hF.xStar‖
              ≤ (1 + max α1 0 * quasiNewtonSigma F hF.xStar (x k) (B k)) *
                    ‖B k - fderiv ℝ F hF.xStar‖ +
                  max α2 0 * quasiNewtonSigma F hF.xStar (x k) (B k) :=
                hBk_succ_raw
          _ = ‖B k - fderiv ℝ F hF.xStar‖ +
                (max α1 0 * quasiNewtonSigma F hF.xStar (x k) (B k)) *
                  ‖B k - fderiv ℝ F hF.xStar‖ +
                max α2 0 * quasiNewtonSigma F hF.xStar (x k) (B k) := by
                ring
          _ ≤ ‖B k - fderiv ℝ F hF.xStar‖ +
                (max α1 0 * quasiNewtonSigma F hF.xStar (x k) (B k)) * (2 * δ) +
                max α2 0 * quasiNewtonSigma F hF.xStar (x k) (B k) := by
                gcongr
          _ = ‖B k - fderiv ℝ F hF.xStar‖ +
                (2 * max α1 0 * δ + max α2 0) *
                  quasiNewtonSigma F hF.xStar (x k) (B k) := by
                ring
          _ ≤ (2 * δ - δ * (1 / 2 : ℝ) ^ k) +
                (2 * max α1 0 * δ + max α2 0) * (ε * (1 / 2 : ℝ) ^ k) := by
                gcongr
          _ ≤ (2 * δ - δ * (1 / 2 : ℝ) ^ k) + (δ / 2) * (1 / 2 : ℝ) ^ k := by
                exact add_le_add_right hαincrement _
          _ = 2 * δ - δ * (1 / 2 : ℝ) ^ (k + 1) := by
                rw [pow_succ']
                ring
      exact ⟨hxnextD, hnext, hBk_succ⟩

/-- Let `hF` be the local convergence assumptions for a Euclidean endomap `F` on `D`.
Suppose the set-valued Jacobian update rule `U` supports local well-definedness on `domU`
and obeys either the additive update bound or the update bound controlled by the maximum
of the current and next iterate errors. There are positive starting radii for the iterate
around `hF.xStar` and for the approximation around `fderiv ℝ F hF.xStar`. For every
initial pair within these radii, a well-defined trajectory exists and every such trajectory
converges linearly to `hF.xStar`. -/
theorem smallStartConvergence_of_update_bound
    (D : Set (EuclideanSpace ℝ (Fin n))) (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    (domU : Set (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))))
    (U : JacobianUpdateFunction (EuclideanSpace ℝ (Fin n)))
    (h_update :
      (∃ γu : ℝ,
        SatisfiesAdditiveLocalUpdateBound U F hF.xStar (fderiv ℝ F hF.xStar) domU γu) ∨
        ∃ α1 α2,
          SatisfiesSigmaLocalUpdateBound U F hF.xStar (fderiv ℝ F hF.xStar) domU α1 α2) :
    ∃ ε > 0, ∃ δ > 0, ∀ x0 B0,
      ‖x0 - hF.xStar‖ < ε →
      ‖B0 - fderiv ℝ F hF.xStar‖ < δ →
      JacobianQuasiNewtonSmallStartConvergence D F domU U hF.xStar x0 B0 := by
  let DFstar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fderiv ℝ F hF.xStar
  let γF0 : ℝ := max hF.gamma 0
  have hγF0_nonneg : 0 ≤ γF0 := by
    simp [γF0]
  have hγF0_add_one_pos : 0 < γF0 + 1 := by
    linarith
  have hDnhds : D ∈ nhds hF.xStar := hF.open_domain.mem_nhds hF.xStar_mem
  rcases Metric.mem_nhds_iff.mp hDnhds with ⟨ρD, hρD_pos, hball⟩
  rcases hF.fderiv_isInvertible.exists_norm_inverse_le with
    ⟨ρ, hρ_pos, ξ, hξ_pos, hInverseBound⟩
  -- In both branches, the orbit estimates yield a geometric bound with factor `1 / 2`.
  rcases h_update with ⟨γu, hAdd⟩ | ⟨α1, α2, hSigma⟩
  · let γu0 : ℝ := max γu 0
    have hγu0_nonneg : 0 ≤ γu0 := by
      simp [γu0]
    let hSupport := hAdd.1
    let hAddBound := hAdd.2
    rcases hSupport.1 with ⟨εs, hεs_pos, δs, hδs_pos, hsmall⟩
    let δ : ℝ := min (δs / 2) (min (ρ / 4) (1 / (8 * ξ)))
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      refine lt_min (half_pos hδs_pos) ?_
      refine lt_min ?_ ?_
      · nlinarith
      · positivity
    have hδ_le_δs_half : δ ≤ δs / 2 := by
      dsimp [δ]
      exact min_le_left _ _
    have hδ_lt_δs : δ < δs := by
      have hhalf_lt : δs / 2 < δs := by
        nlinarith
      exact lt_of_le_of_lt hδ_le_δs_half hhalf_lt
    have hδ_le_rho_quarter : δ ≤ ρ / 4 := by
      dsimp [δ]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ_le_inv : δ ≤ 1 / (8 * ξ) := by
      dsimp [δ]
      exact le_trans (min_le_right _ _) (min_le_right _ _)
    have h2δ_lt_ρ : 2 * δ < ρ := by
      nlinarith
    let ε : ℝ :=
      min (εs / 2) (min (ρD / 2) (min (δ / (3 * γu0 + 1)) (1 / (4 * ξ * (γF0 + 1)))))
    have hε_pos : 0 < ε := by
      dsimp [ε]
      refine lt_min (half_pos hεs_pos) ?_
      refine lt_min (half_pos hρD_pos) ?_
      refine lt_min ?_ ?_
      · positivity
      · positivity
    have hε_le_εs_half : ε ≤ εs / 2 := by
      dsimp [ε]
      exact min_le_left _ _
    have hε_lt_εs : ε < εs := by
      have hhalf_lt : εs / 2 < εs := by
        nlinarith
      exact lt_of_le_of_lt hε_le_εs_half hhalf_lt
    have hε_le_ρD_half : ε ≤ ρD / 2 := by
      dsimp [ε]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hε_lt_ρD : ε < ρD := by
      have hhalf_lt : ρD / 2 < ρD := by
        nlinarith
      exact lt_of_le_of_lt hε_le_ρD_half hhalf_lt
    have hε_le_δratio : ε ≤ δ / (3 * γu0 + 1) := by
      dsimp [ε]
      exact le_trans (min_le_right _ _) <|
        le_trans (min_le_right _ _) (min_le_left _ _)
    have hε_le_inv : ε ≤ 1 / (4 * ξ * (γF0 + 1)) := by
      dsimp [ε]
      exact le_trans (min_le_right _ _) <|
        le_trans (min_le_right _ _) (min_le_right _ _)
    have hγuε : 3 * γu0 * ε ≤ 2 * δ := by
      have hden_pos : 0 < 3 * γu0 + 1 := by
        nlinarith
      have htmp : ε * (3 * γu0 + 1) ≤ δ := by
        exact (le_div_iff₀ hden_pos).mp hε_le_δratio
      nlinarith
    have hγpart :
        ξ * (γF0 * ε) ≤ 1 / 4 := by
      have hγF0ε :
          γF0 * ε ≤ (γF0 + 1) * ε := by
        nlinarith
      have hmain :
          (γF0 + 1) * ε ≤ (γF0 + 1) * (1 / (4 * ξ * (γF0 + 1))) := by
        exact mul_le_mul_of_nonneg_left hε_le_inv (by linarith)
      have hrewrite :
          (γF0 + 1) * (1 / (4 * ξ * (γF0 + 1))) = 1 / (4 * ξ) := by
        field_simp [hξ_pos.ne', hγF0_add_one_pos.ne']
      have htmp : γF0 * ε ≤ 1 / (4 * ξ) := by
        exact hγF0ε.trans (hmain.trans_eq hrewrite)
      have hmul : ξ * (γF0 * ε) ≤ ξ * (1 / (4 * ξ)) := by
        exact mul_le_mul_of_nonneg_left htmp (le_of_lt hξ_pos)
      have hξrewrite : ξ * (1 / (4 * ξ)) = 1 / 4 := by
        field_simp [hξ_pos.ne']
      exact hmul.trans_eq hξrewrite
    have hδpart : ξ * (2 * δ) ≤ 1 / 4 := by
      have htwoδ :
          2 * δ ≤ 2 * (1 / (8 * ξ)) := by
        exact mul_le_mul_of_nonneg_left hδ_le_inv (by positivity)
      have htwoδ' : 2 * δ ≤ 1 / (4 * ξ) := by
        have hrewrite : 2 * (1 / (8 * ξ)) = 1 / (4 * ξ) := by
          field_simp [hξ_pos.ne']
          ring
        exact htwoδ.trans_eq hrewrite
      have hmul : ξ * (2 * δ) ≤ ξ * (1 / (4 * ξ)) := by
        exact mul_le_mul_of_nonneg_left htwoδ' (le_of_lt hξ_pos)
      have hξrewrite : ξ * (1 / (4 * ξ)) = 1 / 4 := by
        field_simp [hξ_pos.ne']
      exact hmul.trans_eq hξrewrite
    have hcontract : ξ * (γF0 * ε + 2 * δ) ≤ 1 / 2 := by
      nlinarith [hγpart, hδpart]
    refine ⟨ε, hε_pos, δ, hδ_pos, ?_⟩
    intro x0 B0 hx0 hB0
    have h0small := hsmall x0 B0 (lt_trans hx0 hε_lt_εs) (lt_trans hB0 hδ_lt_δs)
    rcases h0small with ⟨h0dom, hB0inv⟩
    have hLinear :
        ∀ A : JacobianQuasiNewtonIteration D F domU U x0 B0,
          LinearlyConvergesTo A.x hF.xStar := by
      intro A
      have hOrbit :=
        additiveUpdateOrbitInvariants hF hball hε_pos hε_lt_ρD hInverseBound hAddBound h2δ_lt_ρ
          hγuε hcontract
            (x := A.x) (B := A.B)
            (by simpa [A.x_zero] using le_of_lt hx0)
            (by simpa [A.B_zero, DFstar] using le_of_lt hB0)
            A.in_dom A.matrices_invertible A.step_eq A.update_mem
      exact
        LinearlyConvergesTo.of_geometric_bound (q := 1 / 2) (le_of_lt hε_pos)
          (by constructor <;> norm_num) fun k ↦
          (hOrbit k).2.1
    have hExistsIteration :
        ∃ A : JacobianQuasiNewtonIteration D F domU U x0 B0, LinearlyConvergesTo A.x hF.xStar := by
      rcases hSupport.exists_orbit h0dom hB0inv with
        ⟨x, B, hxzero, hBzero, hinDom, hInvAll, hStepAll, hUpdAll⟩
      have hIteratesMem :
          ∀ k : ℕ, x k ∈ D := by
        intro k
        exact (additiveUpdateOrbitInvariants hF hball hε_pos hε_lt_ρD hInverseBound hAddBound
          h2δ_lt_ρ hγuε hcontract
            (x := x) (B := B)
            (by simpa [hxzero] using le_of_lt hx0)
            (by simpa [hBzero, DFstar] using le_of_lt hB0)
            hinDom hInvAll hStepAll hUpdAll k).1
      let A : JacobianQuasiNewtonIteration D F domU U x0 B0 :=
        { x := x
          B := B
          x_zero := hxzero
          B_zero := hBzero
          iterates_mem := hIteratesMem
          in_dom := hinDom
          matrices_invertible := hInvAll
          step_eq := hStepAll
          update_mem := hUpdAll }
      exact ⟨A, hLinear A⟩
    exact
      { exists_iteration := hExistsIteration
        linear := hLinear }
  · let α10 : ℝ := max α1 0
    let α20 : ℝ := max α2 0
    have hα10_nonneg : 0 ≤ α10 := by
      simp [α10]
    have hα20_nonneg : 0 ≤ α20 := by
      simp [α20]
    let hSupport := hSigma.1
    let hSigmaBound := hSigma.2
    rcases hSupport.1 with ⟨εs, hεs_pos, δs, hδs_pos, hsmall⟩
    let δ : ℝ := min (δs / 2) (min (ρ / 4) (1 / (8 * ξ)))
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      refine lt_min (half_pos hδs_pos) ?_
      refine lt_min ?_ ?_
      · nlinarith
      · positivity
    have hδ_le_δs_half : δ ≤ δs / 2 := by
      dsimp [δ]
      exact min_le_left _ _
    have hδ_lt_δs : δ < δs := by
      have hhalf_lt : δs / 2 < δs := by
        nlinarith
      exact lt_of_le_of_lt hδ_le_δs_half hhalf_lt
    have hδ_le_inv : δ ≤ 1 / (8 * ξ) := by
      dsimp [δ]
      exact le_trans (min_le_right _ _) (min_le_right _ _)
    have hδ_le_rho_quarter : δ ≤ ρ / 4 := by
      dsimp [δ]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    have h2δ_lt_ρ : 2 * δ < ρ := by
      nlinarith
    let ε : ℝ :=
      min (εs / 2)
        (min (ρD / 2)
          (min (δ / (2 * (2 * α10 * δ + α20 + 1))) (1 / (4 * ξ * (γF0 + 1)))))
    have hε_pos : 0 < ε := by
      dsimp [ε]
      refine lt_min (half_pos hεs_pos) ?_
      refine lt_min (half_pos hρD_pos) ?_
      refine lt_min ?_ ?_
      · positivity
      · positivity
    have hε_le_εs_half : ε ≤ εs / 2 := by
      dsimp [ε]
      exact min_le_left _ _
    have hε_lt_εs : ε < εs := by
      have hhalf_lt : εs / 2 < εs := by
        nlinarith
      exact lt_of_le_of_lt hε_le_εs_half hhalf_lt
    have hε_le_ρD_half : ε ≤ ρD / 2 := by
      dsimp [ε]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hε_lt_ρD : ε < ρD := by
      have hhalf_lt : ρD / 2 < ρD := by
        nlinarith
      exact lt_of_le_of_lt hε_le_ρD_half hhalf_lt
    have hε_le_sigmaRatio : ε ≤ δ / (2 * (2 * α10 * δ + α20 + 1)) := by
      dsimp [ε]
      exact le_trans (min_le_right _ _) <|
        le_trans (min_le_right _ _) (min_le_left _ _)
    have hε_le_inv : ε ≤ 1 / (4 * ξ * (γF0 + 1)) := by
      dsimp [ε]
      exact le_trans (min_le_right _ _) <|
        le_trans (min_le_right _ _) (min_le_right _ _)
    have hαεδ : 2 * (2 * α10 * δ + α20) * ε ≤ δ := by
      have hden_pos : 0 < 2 * (2 * α10 * δ + α20 + 1) := by
        positivity
      have htmp : ε * (2 * (2 * α10 * δ + α20 + 1)) ≤ δ := by
        exact (le_div_iff₀ hden_pos).mp hε_le_sigmaRatio
      nlinarith
    have hγpart :
        ξ * (γF0 * ε) ≤ 1 / 4 := by
      have hγF0ε :
          γF0 * ε ≤ (γF0 + 1) * ε := by
        nlinarith
      have hmain :
          (γF0 + 1) * ε ≤ (γF0 + 1) * (1 / (4 * ξ * (γF0 + 1))) := by
        exact mul_le_mul_of_nonneg_left hε_le_inv (by linarith)
      have hrewrite :
          (γF0 + 1) * (1 / (4 * ξ * (γF0 + 1))) = 1 / (4 * ξ) := by
        field_simp [hξ_pos.ne', hγF0_add_one_pos.ne']
      have htmp : γF0 * ε ≤ 1 / (4 * ξ) := by
        exact hγF0ε.trans (hmain.trans_eq hrewrite)
      have hmul : ξ * (γF0 * ε) ≤ ξ * (1 / (4 * ξ)) := by
        exact mul_le_mul_of_nonneg_left htmp (le_of_lt hξ_pos)
      have hξrewrite : ξ * (1 / (4 * ξ)) = 1 / 4 := by
        field_simp [hξ_pos.ne']
      exact hmul.trans_eq hξrewrite
    have hδpart : ξ * (2 * δ) ≤ 1 / 4 := by
      have htwoδ :
          2 * δ ≤ 2 * (1 / (8 * ξ)) := by
        exact mul_le_mul_of_nonneg_left hδ_le_inv (by positivity)
      have htwoδ' : 2 * δ ≤ 1 / (4 * ξ) := by
        have hrewrite : 2 * (1 / (8 * ξ)) = 1 / (4 * ξ) := by
          field_simp [hξ_pos.ne']
          ring
        exact htwoδ.trans_eq hrewrite
      have hmul : ξ * (2 * δ) ≤ ξ * (1 / (4 * ξ)) := by
        exact mul_le_mul_of_nonneg_left htwoδ' (le_of_lt hξ_pos)
      have hξrewrite : ξ * (1 / (4 * ξ)) = 1 / 4 := by
        field_simp [hξ_pos.ne']
      exact hmul.trans_eq hξrewrite
    have hcontract : ξ * (γF0 * ε + 2 * δ) ≤ 1 / 2 := by
      nlinarith [hγpart, hδpart]
    refine ⟨ε, hε_pos, δ, hδ_pos, ?_⟩
    intro x0 B0 hx0 hB0
    have h0small := hsmall x0 B0 (lt_trans hx0 hε_lt_εs) (lt_trans hB0 hδ_lt_δs)
    rcases h0small with ⟨h0dom, hB0inv⟩
    have hLinear :
        ∀ A : JacobianQuasiNewtonIteration D F domU U x0 B0,
          LinearlyConvergesTo A.x hF.xStar := by
      intro A
      have hOrbit :=
        sigmaUpdateOrbitInvariants hF hball hε_pos hε_lt_ρD hInverseBound hSigmaBound h2δ_lt_ρ
          hαεδ hcontract
            (x := A.x) (B := A.B)
            (by simpa [A.x_zero] using le_of_lt hx0)
            (by simpa [A.B_zero, DFstar] using le_of_lt hB0)
            A.in_dom A.matrices_invertible A.step_eq A.update_mem
      exact
        LinearlyConvergesTo.of_geometric_bound (q := 1 / 2) (le_of_lt hε_pos)
          (by constructor <;> norm_num) fun k ↦
          (hOrbit k).2.1
    have hExistsIteration :
        ∃ A : JacobianQuasiNewtonIteration D F domU U x0 B0, LinearlyConvergesTo A.x hF.xStar := by
      rcases hSupport.exists_orbit h0dom hB0inv with
        ⟨x, B, hxzero, hBzero, hinDom, hInvAll, hStepAll, hUpdAll⟩
      have hIteratesMem :
          ∀ k : ℕ, x k ∈ D := by
        intro k
        exact (sigmaUpdateOrbitInvariants hF hball hε_pos hε_lt_ρD hInverseBound hSigmaBound
          h2δ_lt_ρ hαεδ hcontract
            (x := x) (B := B)
            (by simpa [hxzero] using le_of_lt hx0)
            (by simpa [hBzero, DFstar] using le_of_lt hB0)
            hinDom hInvAll hStepAll hUpdAll k).1
      let A : JacobianQuasiNewtonIteration D F domU U x0 B0 :=
        { x := x
          B := B
          x_zero := hxzero
          B_zero := hBzero
          iterates_mem := hIteratesMem
          in_dom := hinDom
          matrices_invertible := hInvAll
          step_eq := hStepAll
          update_mem := hUpdAll }
      exact ⟨A, hLinear A⟩
    exact
      { exists_iteration := hExistsIteration
        linear := hLinear }

/-- The inverse iteration support condition gives positive radii for admissibility and
initial invertibility near the selected zero and its reference inverse derivative. -/
private lemma smallStartAdmissible_of_inverseSupport
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {domU : Set (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))} {U : JacobianUpdateFunction (EuclideanSpace ℝ (Fin n))}
    (hSupport :
      SupportsLocalWellDefinedInverseJacobianIteration U F hF.xStar hF.referenceInverse domU) :
    ∃ ε > 0, ∃ δ > 0, ∀ x0 H0,
      ‖x0 - hF.xStar‖ < ε →
      ‖H0 - hF.referenceInverse‖ < δ →
      (x0, H0) ∈ domU ∧ H0.IsInvertible := by
  exact hSupport.1

/-- An admissible invertible initial pair extends to an inverse quasi-Newton orbit that
stays in `domU`, stays invertible, and follows the update rule `U`. -/
private lemma existsInverseOrbitInDomOfSupportedSmallStart
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {domU : Set (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))} {U : JacobianUpdateFunction (EuclideanSpace ℝ (Fin n))}
    (hSupport :
      SupportsLocalWellDefinedInverseJacobianIteration U F hF.xStar hF.referenceInverse domU)
    {x0 : EuclideanSpace ℝ (Fin n)} {H0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (h0 : (x0, H0) ∈ domU)
    (hH0 : H0.IsInvertible) :
    ∃ x : ℕ → EuclideanSpace ℝ (Fin n), ∃ H : ℕ → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
      x 0 = x0 ∧
      H 0 = H0 ∧
      (∀ k : ℕ, (x k, H k) ∈ domU) ∧
      (∀ k : ℕ, (H k).IsInvertible) ∧
      (∀ k : ℕ, x (k + 1) = inverseQuasiNewtonNextIterate F (x k) (H k)) ∧
      (∀ k : ℕ, H (k + 1) ∈ U (x k) (H k)) := by
  classical
  let nextState :
      {p : EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) // p ∈ domU ∧ p.2.IsInvertible} →
        {p : EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) // p ∈ domU ∧ p.2.IsInvertible} := fun p ↦
          let Hnext : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := Classical.choose (hSupport.2.1 p.1.1 p.1.2 p.2.1 p.2.2)
          let hHnext_mem : Hnext ∈ U p.1.1 p.1.2 := Classical.choose_spec
            (hSupport.2.1 p.1.1 p.1.2 p.2.1 p.2.2)
          let hAdvance := hSupport.2.2 p.1.1 p.1.2 Hnext p.2.1 p.2.2 hHnext_mem
          ⟨(inverseQuasiNewtonNextIterate F p.1.1 p.1.2, Hnext), hAdvance.2, hAdvance.1⟩
  let orbit : ℕ → {p : EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) // p ∈ domU ∧ p.2.IsInvertible} :=
    Nat.rec ⟨(x0, H0), h0, hH0⟩ fun _ p ↦ nextState p
  refine ⟨fun k ↦ (orbit k).1.1, fun k ↦ (orbit k).1.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- The recursive inverse orbit starts from the prescribed initial iterate.
    rfl
  · -- The recursive inverse orbit starts from the prescribed initial inverse approximation.
    rfl
  · -- Every recursive inverse state stays in the admissibility set by construction.
    intro k
    exact (orbit k).2.1
  · -- Every recursive inverse approximation stays invertible by construction.
    intro k
    exact (orbit k).2.2
  · -- The first component of each successor state is the inverse quasi-Newton next iterate.
    intro k
    change (nextState (orbit k)).1.1 = inverseQuasiNewtonNextIterate F (orbit k).1.1 (orbit k).1.2
    simp [nextState]
  · -- The second component of each successor state is chosen from the update set `U`.
    intro k
    change (nextState (orbit k)).1.2 ∈ U (orbit k).1.1 (orbit k).1.2
    change
      Classical.choose
          (hSupport.2.1 (orbit k).1.1 (orbit k).1.2 (orbit k).2.1 (orbit k).2.2) ∈
        U (orbit k).1.1 (orbit k).1.2
    exact Classical.choose_spec
      (hSupport.2.1 (orbit k).1.1 (orbit k).1.2 (orbit k).2.1 (orbit k).2.2)

/-- Inverse approximations in a sufficiently small ball about `hF.referenceInverse`
have uniformly bounded operator norm. -/
private lemma normBoundNearReferenceInverse
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F) :
    ∃ ρ > 0, ∃ ξ > 0, ∀ ⦃H : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))⦄,
      ‖H - hF.referenceInverse‖ < ρ →
      ‖H‖ ≤ ξ := by
  refine
    ⟨1, zero_lt_one, ‖hF.referenceInverse‖ + 1,
      add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one, ?_⟩
  intro H hH
  have htriangle :
      ‖H‖ ≤ ‖H - hF.referenceInverse‖ + ‖hF.referenceInverse‖ := by
    calc
      ‖H‖ = ‖(H - hF.referenceInverse) + hF.referenceInverse‖ := by
        rw [sub_add_cancel]
      _ ≤ ‖H - hF.referenceInverse‖ + ‖hF.referenceInverse‖ := norm_add_le _ _
  have hsum :
      ‖H - hF.referenceInverse‖ + ‖hF.referenceInverse‖ ≤ 1 + ‖hF.referenceInverse‖ := by
    nlinarith [show ‖H - hF.referenceInverse‖ ≤ 1 by exact le_of_lt hH,
      show 0 ≤ ‖hF.referenceInverse‖ by exact norm_nonneg _]
  simpa [add_comm] using htriangle.trans hsum

/-- At a point in `D`, the inverse quasi-Newton step error is bounded in terms of the
current iterate error, the operator norm, and the error in the inverse approximation. -/
private lemma inverseQuasiNewtonNextError_le
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {x : EuclideanSpace ℝ (Fin n)} {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ D) :
    ‖inverseQuasiNewtonNextIterate F x H - hF.xStar‖ ≤
      (‖H‖ * (max hF.gamma 0 * ‖x - hF.xStar‖) +
        ‖fderiv ℝ F hF.xStar‖ * ‖H - hF.referenceInverse‖) * ‖x - hF.xStar‖ := by
  let DFstar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fderiv ℝ F hF.xStar
  let e : EuclideanSpace ℝ (Fin n) := x - hF.xStar
  let remainder : EuclideanSpace ℝ (Fin n) := -F x + F hF.xStar + DFstar e
  have hRef_apply : hF.referenceInverse (DFstar e) = e := by
    simpa [DFstar, HasQuasiNewtonLocalConvergenceAssumptions.referenceInverse] using
      hF.fderiv_isInvertible.inverse_apply_self e
  have hsplit :
      hF.referenceInverse (DFstar e) =
        H (DFstar e) + (hF.referenceInverse - H) (DFstar e) := by
    calc
      hF.referenceInverse (DFstar e)
          = H (DFstar e) + (hF.referenceInverse (DFstar e) - H (DFstar e)) := by
              abel_nf
      _ = H (DFstar e) + (hF.referenceInverse - H) (DFstar e) := by
            rfl
  have hsubComm :
      hF.referenceInverse (DFstar e) - H (F x) =
        -H (F x) + hF.referenceInverse (DFstar e) := by
    calc
      hF.referenceInverse (DFstar e) - H (F x)
          = hF.referenceInverse (DFstar e) + (-H (F x)) := by
              rw [sub_eq_add_neg]
      _ = -H (F x) + hF.referenceInverse (DFstar e) := add_comm _ _
  have hremainder_eq : remainder = DFstar e - F x := by
    simp [remainder, hF.map_xStar, sub_eq_add_neg]
    abel_nf
  have hstep :
      inverseQuasiNewtonNextIterate F x H - hF.xStar =
        H remainder + (hF.referenceInverse - H) (DFstar e) := by
    -- Rewrite the inverse step around `hF.referenceInverse` and the linearization remainder.
    calc
      inverseQuasiNewtonNextIterate F x H - hF.xStar = e - H (F x) := by
        simp [inverseQuasiNewtonNextIterate, e, sub_eq_add_neg]
        abel_nf
      _ = hF.referenceInverse (DFstar e) - H (F x) := by
        exact congrArg (fun y ↦ y - H (F x)) hRef_apply.symm
      _ = -H (F x) + hF.referenceInverse (DFstar e) := hsubComm
      _ = H (DFstar e) - H (F x) + (hF.referenceInverse - H) (DFstar e) := by
        rw [hsplit, sub_eq_add_neg]
        abel_nf
      _ = H (DFstar e - F x) + (hF.referenceInverse - H) (DFstar e) := by
        have hmap : H (DFstar e - F x) = H (DFstar e) - H (F x) := by
          rw [map_sub]
        rw [hmap]
      _ = H remainder + (hF.referenceInverse - H) (DFstar e) := by
        rw [hremainder_eq]
  have hremainder :
      ‖remainder‖ ≤ max hF.gamma 0 * ‖e‖ * ‖e‖ := by
    -- The Taylor remainder estimate controls the nonlinear term at `xStar`.
    have hremainder_eq :
        remainder = -(F x - F hF.xStar - DFstar e) := by
      simp [remainder, sub_eq_add_neg]
      abel
    calc
      ‖remainder‖ = ‖F x - F hF.xStar - DFstar e‖ := by
          rw [hremainder_eq, norm_neg]
      _ ≤ max hF.gamma 0 * (‖x - hF.xStar‖ + 2 * ‖hF.xStar - hF.xStar‖) * ‖x - hF.xStar‖ := by
            exact linearizationRemainder_le_errorControl F hF hx hF.xStar_mem
      _ = max hF.gamma 0 * ‖e‖ * ‖e‖ := by
            simp [e]
  have hdefect :
      ‖(hF.referenceInverse - H) (DFstar e)‖ ≤
        ‖H - hF.referenceInverse‖ * (‖DFstar‖ * ‖e‖) := by
    -- Move the inverse-approximation defect to the rewrite-friendly `H - hF.referenceInverse`.
    have hswap :
        (hF.referenceInverse - H) (DFstar e) = -((H - hF.referenceInverse) (DFstar e)) := by
      simp
    calc
      ‖(hF.referenceInverse - H) (DFstar e)‖ = ‖(H - hF.referenceInverse) (DFstar e)‖ := by
          rw [hswap, norm_neg]
      _ ≤ ‖H - hF.referenceInverse‖ * ‖DFstar e‖ :=
            (H - hF.referenceInverse).le_opNorm (DFstar e)
      _ ≤ ‖H - hF.referenceInverse‖ * (‖DFstar‖ * ‖e‖) := by
            exact mul_le_mul_of_nonneg_left (DFstar.le_opNorm e) (norm_nonneg _)
  have hfactor :
      ‖H‖ * (max hF.gamma 0 * ‖e‖ * ‖e‖) +
          ‖DFstar‖ * ‖H - hF.referenceInverse‖ * ‖e‖ =
        (‖H‖ * (max hF.gamma 0 * ‖e‖) +
          ‖DFstar‖ * ‖H - hF.referenceInverse‖) * ‖e‖ := by
    ring
  -- Combine the exact step identity with the remainder and defect bounds.
  calc
    ‖inverseQuasiNewtonNextIterate F x H - hF.xStar‖ =
        ‖H remainder + (hF.referenceInverse - H) (DFstar e)‖ := by
          rw [hstep]
    _ ≤ ‖H remainder‖ + ‖(hF.referenceInverse - H) (DFstar e)‖ := norm_add_le _ _
    _ ≤ ‖H‖ * ‖remainder‖ + ‖(hF.referenceInverse - H) (DFstar e)‖ := by
          exact add_le_add (H.le_opNorm _) le_rfl
    _ ≤ ‖H‖ * (max hF.gamma 0 * ‖e‖ * ‖e‖) +
          ‖H - hF.referenceInverse‖ * (‖DFstar‖ * ‖e‖) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hremainder (norm_nonneg _)) hdefect
    _ = ‖H‖ * (max hF.gamma 0 * ‖e‖ * ‖e‖) +
          ‖DFstar‖ * ‖H - hF.referenceInverse‖ * ‖e‖ := by
          ring
    _ = (‖H‖ * (max hF.gamma 0 * ‖x - hF.xStar‖) +
          ‖fderiv ℝ F hF.xStar‖ * ‖H - hF.referenceInverse‖) * ‖x - hF.xStar‖ := by
          simpa [e, DFstar] using hfactor

/-- When the uniform inverse norm and inverse-error bounds give a contraction coefficient
at most one half, the next iterate has error at most `ε * (1 / 2)^(k + 1)`. -/
private lemma inverseHalfRateNextError_of_uniformBounds
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {x : EuclideanSpace ℝ (Fin n)} {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {ξ ε δ : ℝ} {k : ℕ}
    (hx : x ∈ D)
    (hHnorm : ‖H‖ ≤ ξ)
    (hHclose : ‖H - hF.referenceInverse‖ ≤ 2 * δ)
    (hxerr : ‖x - hF.xStar‖ ≤ ε * (1 / 2 : ℝ) ^ k)
    (hcontract :
      ξ * (max hF.gamma 0 * ε) + ‖fderiv ℝ F hF.xStar‖ * (2 * δ) ≤ 1 / 2) :
    ‖inverseQuasiNewtonNextIterate F x H - hF.xStar‖ ≤ ε * (1 / 2 : ℝ) ^ (k + 1) := by
  let DFstar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fderiv ℝ F hF.xStar
  have hξ_nonneg : 0 ≤ ξ := by
    exact le_trans (norm_nonneg _) hHnorm
  have hδ_nonneg : 0 ≤ δ := by
    nlinarith [norm_nonneg (H - hF.referenceInverse), hHclose]
  have hεpow_nonneg : 0 ≤ ε * (1 / 2 : ℝ) ^ k := by
    exact le_trans (norm_nonneg _) hxerr
  have hpow_pos : 0 < (1 / 2 : ℝ) ^ k := by
    positivity
  have hε_nonneg : 0 ≤ ε := by
    nlinarith
  have hpow_le_one : (1 / 2 : ℝ) ^ k ≤ 1 := by
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hγ_nonneg : 0 ≤ max hF.gamma 0 := by
    simp
  have hstep :=
    inverseQuasiNewtonNextError_le (hF := hF) (x := x) (H := H) hx
  have hinner :
      (‖H‖ * (max hF.gamma 0 * ‖x - hF.xStar‖) + ‖DFstar‖ * ‖H - hF.referenceInverse‖) *
          ‖x - hF.xStar‖ ≤
        (ξ * (max hF.gamma 0 * (ε * (1 / 2 : ℝ) ^ k)) + ‖DFstar‖ * (2 * δ)) *
          (ε * (1 / 2 : ℝ) ^ k) := by
    gcongr
  have hεpow_le_ε : ε * (1 / 2 : ℝ) ^ k ≤ ε := by
    exact mul_le_of_le_one_right hε_nonneg hpow_le_one
  have hcoeff :
      ξ * (max hF.gamma 0 * (ε * (1 / 2 : ℝ) ^ k)) + ‖DFstar‖ * (2 * δ) ≤
        ξ * (max hF.gamma 0 * ε) + ‖DFstar‖ * (2 * δ) := by
    have hγcoeff :
        max hF.gamma 0 * (ε * (1 / 2 : ℝ) ^ k) ≤ max hF.gamma 0 * ε := by
      exact mul_le_mul_of_nonneg_left hεpow_le_ε hγ_nonneg
    have hγterm :
        ξ * (max hF.gamma 0 * (ε * (1 / 2 : ℝ) ^ k)) ≤ ξ * (max hF.gamma 0 * ε) := by
      exact mul_le_mul_of_nonneg_left hγcoeff hξ_nonneg
    simpa [add_comm, add_left_comm, add_assoc] using
      add_le_add_right hγterm (‖DFstar‖ * (2 * δ))
  -- Apply the one-step estimate, then isolate the common contraction coefficient.
  calc
    ‖inverseQuasiNewtonNextIterate F x H - hF.xStar‖
        ≤ (‖H‖ * (max hF.gamma 0 * ‖x - hF.xStar‖) +
            ‖DFstar‖ * ‖H - hF.referenceInverse‖) * ‖x - hF.xStar‖ := hstep
    _ ≤ (ξ * (max hF.gamma 0 * (ε * (1 / 2 : ℝ) ^ k)) + ‖DFstar‖ * (2 * δ)) *
          (ε * (1 / 2 : ℝ) ^ k) := hinner
    _ ≤ (ξ * (max hF.gamma 0 * ε) + ‖DFstar‖ * (2 * δ)) * (ε * (1 / 2 : ℝ) ^ k) := by
          exact mul_le_mul_of_nonneg_right hcoeff hεpow_nonneg
    _ ≤ (1 / 2 : ℝ) * (ε * (1 / 2 : ℝ) ^ k) := by
          exact mul_le_mul_of_nonneg_right hcontract hεpow_nonneg
    _ = ε * (1 / 2 : ℝ) ^ (k + 1) := by
          rw [pow_succ']
          ring

/-- The maximum of the two endpoint errors is bounded by any common upper bound
for those errors. -/
private lemma inverseQuasiNewtonSigma_le_of_error_bounds
    {x xNext xStar : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hx : ‖x - xStar‖ ≤ r)
    (hnext : ‖xNext - xStar‖ ≤ r) :
    inverseQuasiNewtonSigma x xNext xStar ≤ r := by
  -- Normalize the inverse-side `σ` quantity to a maximum of the two endpoint errors.
  simpa [inverseQuasiNewtonSigma, max_le_iff] using And.intro hx hnext

/-- Under the additive inverse update bound, the orbit stays in `D`, and the iterate
errors and accumulated inverse errors satisfy their respective dyadic bounds. -/
private lemma inverseAdditiveUpdateOrbitInvariants
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {domU : Set (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))} {U : JacobianUpdateFunction (EuclideanSpace ℝ (Fin n))}
    {γu ρD ρ ξ ε δ : ℝ}
    (hball : Metric.ball hF.xStar ρD ⊆ D)
    (hε_pos : 0 < ε)
    (hε_lt_ρD : ε < ρD)
    (hnorm : ∀ ⦃H : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))⦄, ‖H - hF.referenceInverse‖ < ρ → ‖H‖ ≤ ξ)
    (hadd :
      ∀ x H Hnext,
        (x, H) ∈ domU →
        Hnext ∈ U x H →
          ‖Hnext - hF.referenceInverse‖ ≤
            ‖H - hF.referenceInverse‖ +
              (γu / 2) *
                (‖inverseQuasiNewtonNextIterate F x H - hF.xStar‖ + ‖x - hF.xStar‖))
    (h2δ_lt_ρ : 2 * δ < ρ)
    (hγuε : 3 * max γu 0 * ε ≤ 2 * δ)
    (hcontract :
      ξ * (max hF.gamma 0 * ε) + ‖fderiv ℝ F hF.xStar‖ * (2 * δ) ≤ 1 / 2)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {H : ℕ → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hx0 : ‖x 0 - hF.xStar‖ ≤ ε)
    (hH0 : ‖H 0 - hF.referenceInverse‖ ≤ δ)
    (hinDom : ∀ k : ℕ, (x k, H k) ∈ domU)
    (hStep : ∀ k : ℕ, x (k + 1) = inverseQuasiNewtonNextIterate F (x k) (H k))
    (hUpd : ∀ k : ℕ, H (k + 1) ∈ U (x k) (H k)) :
    ∀ k : ℕ,
      x k ∈ D ∧
        ‖x k - hF.xStar‖ ≤ ε * (1 / 2 : ℝ) ^ k ∧
          ‖H k - hF.referenceInverse‖ ≤ 2 * δ - δ * (1 / 2 : ℝ) ^ k := by
  have hδ_nonneg : 0 ≤ δ := by
    nlinarith [norm_nonneg (H 0 - hF.referenceInverse), hH0]
  intro k
  induction k with
  | zero =>
      -- The initial inverse state is small enough to lie in the domain ball and satisfy the
      -- dyadic bound.
      refine ⟨?_, ?_, ?_⟩
      · apply hball
        simpa [Metric.mem_ball, dist_eq_norm] using lt_of_le_of_lt hx0 hε_lt_ρD
      · simpa using hx0
      · have hδ_eq : 2 * δ - δ = δ := by
          ring
        simpa [hδ_eq] using hH0
  | succ k hk =>
      rcases hk with ⟨hxkD, hxk, hHk⟩
      have hpow_nonneg : 0 ≤ (1 / 2 : ℝ) ^ k := by
        positivity
      have hHk_two_delta : ‖H k - hF.referenceInverse‖ ≤ 2 * δ := by
        nlinarith
      have hHk_lt_ρ : ‖H k - hF.referenceInverse‖ < ρ := by
        exact lt_of_le_of_lt hHk_two_delta h2δ_lt_ρ
      have hNormBound : ‖H k‖ ≤ ξ := hnorm hHk_lt_ρ
      have hnext_raw :
          ‖inverseQuasiNewtonNextIterate F (x k) (H k) - hF.xStar‖ ≤
            ε * (1 / 2 : ℝ) ^ (k + 1) := by
        -- The current iterate and inverse approximation fit the uniform contraction lemma.
        exact inverseHalfRateNextError_of_uniformBounds hF hxkD hNormBound hHk_two_delta hxk
          hcontract
      have hnext :
          ‖x (k + 1) - hF.xStar‖ ≤ ε * (1 / 2 : ℝ) ^ (k + 1) := by
        simpa [hStep k] using hnext_raw
      have hpow_lt_one : (1 / 2 : ℝ) ^ (k + 1) < 1 := by
        exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero _)
      have hxnext_lt_ρD : ‖x (k + 1) - hF.xStar‖ < ρD := by
        calc
          ‖x (k + 1) - hF.xStar‖ ≤ ε * (1 / 2 : ℝ) ^ (k + 1) := hnext
          _ < ε := mul_lt_of_lt_one_right hε_pos hpow_lt_one
          _ < ρD := hε_lt_ρD
      have hxnextD : x (k + 1) ∈ D := by
        apply hball
        simpa [Metric.mem_ball, dist_eq_norm] using hxnext_lt_ρD
      have hγu_scaled :
          (γu / 2) * (‖inverseQuasiNewtonNextIterate F (x k) (H k) - hF.xStar‖ +
              ‖x k - hF.xStar‖) ≤
            (max γu 0 / 2) *
              (‖inverseQuasiNewtonNextIterate F (x k) (H k) - hF.xStar‖ +
                ‖x k - hF.xStar‖) := by
        have hsum_nonneg :
            0 ≤ ‖inverseQuasiNewtonNextIterate F (x k) (H k) - hF.xStar‖ +
                ‖x k - hF.xStar‖ := by
          positivity
        have hcoef : γu / 2 ≤ max γu 0 / 2 := by
          nlinarith [le_max_left γu 0]
        exact mul_le_mul_of_nonneg_right hcoef hsum_nonneg
      have hHk_succ_raw :
          ‖H (k + 1) - hF.referenceInverse‖ ≤
            ‖H k - hF.referenceInverse‖ +
              (max γu 0 / 2) *
                (‖inverseQuasiNewtonNextIterate F (x k) (H k) - hF.xStar‖ +
                  ‖x k - hF.xStar‖) := by
        exact le_trans (hadd (x k) (H k) (H (k + 1)) (hinDom k) (hUpd k)) <|
          add_le_add_right hγu_scaled _
      have hγuε_quarter : (3 * max γu 0 * ε) / 4 ≤ δ / 2 := by
        nlinarith
      have hHk_succ :
          ‖H (k + 1) - hF.referenceInverse‖ ≤
            2 * δ - δ * (1 / 2 : ℝ) ^ (k + 1) := by
        -- The additive inverse update contributes at most one more dyadic error increment.
        calc
          ‖H (k + 1) - hF.referenceInverse‖
              ≤ ‖H k - hF.referenceInverse‖ +
                  (max γu 0 / 2) *
                    (‖inverseQuasiNewtonNextIterate F (x k) (H k) - hF.xStar‖ +
                      ‖x k - hF.xStar‖) :=
                hHk_succ_raw
          _ ≤ (2 * δ - δ * (1 / 2 : ℝ) ^ k) +
                (max γu 0 / 2) * (ε * (1 / 2 : ℝ) ^ (k + 1) + ε * (1 / 2 : ℝ) ^ k) := by
                gcongr
          _ = (2 * δ - δ * (1 / 2 : ℝ) ^ k) +
                ((3 * max γu 0 * ε) / 4) * (1 / 2 : ℝ) ^ k := by
                rw [pow_succ']
                ring
          _ ≤ (2 * δ - δ * (1 / 2 : ℝ) ^ k) + (δ / 2) * (1 / 2 : ℝ) ^ k := by
                exact add_le_add_right (mul_le_mul_of_nonneg_right hγuε_quarter hpow_nonneg) _
          _ = 2 * δ - δ * (1 / 2 : ℝ) ^ (k + 1) := by
                rw [pow_succ']
                ring
      exact ⟨hxnextD, hnext, hHk_succ⟩

/-- Under the σ-controlled inverse update bound, the orbit stays in `D`, and the iterate
errors and accumulated inverse errors satisfy their respective dyadic bounds. -/
private lemma inverseSigmaUpdateOrbitInvariants
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {domU : Set (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))} {U : JacobianUpdateFunction (EuclideanSpace ℝ (Fin n))}
    {α1 α2 ρD ρ ξ ε δ : ℝ}
    (hball : Metric.ball hF.xStar ρD ⊆ D)
    (hε_pos : 0 < ε)
    (hε_lt_ρD : ε < ρD)
    (hnorm : ∀ ⦃H : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))⦄, ‖H - hF.referenceInverse‖ < ρ → ‖H‖ ≤ ξ)
    (hsigma :
      ∀ x H Hnext,
        (x, H) ∈ domU →
        Hnext ∈ U x H →
          ‖Hnext - hF.referenceInverse‖ ≤
            (1 + α1 *
                inverseQuasiNewtonSigma x (inverseQuasiNewtonNextIterate F x H) hF.xStar) *
              ‖H - hF.referenceInverse‖ +
            α2 *
              inverseQuasiNewtonSigma x (inverseQuasiNewtonNextIterate F x H) hF.xStar)
    (h2δ_lt_ρ : 2 * δ < ρ)
    (hαεδ : 2 * (2 * max α1 0 * δ + max α2 0) * ε ≤ δ)
    (hcontract :
      ξ * (max hF.gamma 0 * ε) + ‖fderiv ℝ F hF.xStar‖ * (2 * δ) ≤ 1 / 2)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {H : ℕ → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hx0 : ‖x 0 - hF.xStar‖ ≤ ε)
    (hH0 : ‖H 0 - hF.referenceInverse‖ ≤ δ)
    (hinDom : ∀ k : ℕ, (x k, H k) ∈ domU)
    (hStep : ∀ k : ℕ, x (k + 1) = inverseQuasiNewtonNextIterate F (x k) (H k))
    (hUpd : ∀ k : ℕ, H (k + 1) ∈ U (x k) (H k)) :
    ∀ k : ℕ,
      x k ∈ D ∧
        ‖x k - hF.xStar‖ ≤ ε * (1 / 2 : ℝ) ^ k ∧
          ‖H k - hF.referenceInverse‖ ≤ 2 * δ - δ * (1 / 2 : ℝ) ^ k := by
  have hδ_nonneg : 0 ≤ δ := by
    nlinarith [norm_nonneg (H 0 - hF.referenceInverse), hH0]
  intro k
  induction k with
  | zero =>
      -- The initial inverse state already satisfies the claimed dyadic bounds.
      refine ⟨?_, ?_, ?_⟩
      · apply hball
        simpa [Metric.mem_ball, dist_eq_norm] using lt_of_le_of_lt hx0 hε_lt_ρD
      · simpa using hx0
      · have hδ_eq : 2 * δ - δ = δ := by
          ring
        simpa [hδ_eq] using hH0
  | succ k hk =>
      rcases hk with ⟨hxkD, hxk, hHk⟩
      have hpow_nonneg : 0 ≤ (1 / 2 : ℝ) ^ k := by
        positivity
      have hHk_two_delta : ‖H k - hF.referenceInverse‖ ≤ 2 * δ := by
        nlinarith
      have hHk_lt_ρ : ‖H k - hF.referenceInverse‖ < ρ := by
        exact lt_of_le_of_lt hHk_two_delta h2δ_lt_ρ
      have hNormBound : ‖H k‖ ≤ ξ := hnorm hHk_lt_ρ
      have hnext_raw :
          ‖inverseQuasiNewtonNextIterate F (x k) (H k) - hF.xStar‖ ≤
            ε * (1 / 2 : ℝ) ^ (k + 1) := by
        -- Reuse the common inverse half-rate contraction once the inverse error is uniformly
        -- bounded.
        exact inverseHalfRateNextError_of_uniformBounds hF hxkD hNormBound hHk_two_delta hxk
          hcontract
      have hnext :
          ‖x (k + 1) - hF.xStar‖ ≤ ε * (1 / 2 : ℝ) ^ (k + 1) := by
        simpa [hStep k] using hnext_raw
      have hpow_lt_one : (1 / 2 : ℝ) ^ (k + 1) < 1 := by
        exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero _)
      have hxnext_lt_ρD : ‖x (k + 1) - hF.xStar‖ < ρD := by
        calc
          ‖x (k + 1) - hF.xStar‖ ≤ ε * (1 / 2 : ℝ) ^ (k + 1) := hnext
          _ < ε := mul_lt_of_lt_one_right hε_pos hpow_lt_one
          _ < ρD := hε_lt_ρD
      have hxnextD : x (k + 1) ∈ D := by
        apply hball
        simpa [Metric.mem_ball, dist_eq_norm] using hxnext_lt_ρD
      have hσ_bound :
          inverseQuasiNewtonSigma (x k) (inverseQuasiNewtonNextIterate F (x k) (H k)) hF.xStar ≤
            ε * (1 / 2 : ℝ) ^ k := by
        apply inverseQuasiNewtonSigma_le_of_error_bounds
        · exact hxk
        · calc
            ‖inverseQuasiNewtonNextIterate F (x k) (H k) - hF.xStar‖
                ≤ ε * (1 / 2 : ℝ) ^ (k + 1) := hnext_raw
            _ ≤ ε * (1 / 2 : ℝ) ^ k := by
                  rw [pow_succ']
                  nlinarith
      have hσ_nonneg :
          0 ≤ inverseQuasiNewtonSigma (x k) (inverseQuasiNewtonNextIterate F (x k) (H k))
            hF.xStar := by
        simp [inverseQuasiNewtonSigma]
      have hα1_scaled :
          α1 *
              inverseQuasiNewtonSigma (x k) (inverseQuasiNewtonNextIterate F (x k) (H k))
                hF.xStar ≤
            max α1 0 *
              inverseQuasiNewtonSigma (x k) (inverseQuasiNewtonNextIterate F (x k) (H k))
                hF.xStar := by
        exact mul_le_mul_of_nonneg_right (by exact le_max_left _ _) hσ_nonneg
      have hα2_scaled :
          α2 *
              inverseQuasiNewtonSigma (x k) (inverseQuasiNewtonNextIterate F (x k) (H k))
                hF.xStar ≤
            max α2 0 *
              inverseQuasiNewtonSigma (x k) (inverseQuasiNewtonNextIterate F (x k) (H k))
                hF.xStar := by
        exact mul_le_mul_of_nonneg_right (by exact le_max_left _ _) hσ_nonneg
      have hHk_succ_raw :
          ‖H (k + 1) - hF.referenceInverse‖ ≤
            (1 +
                max α1 0 *
                  inverseQuasiNewtonSigma (x k)
                    (inverseQuasiNewtonNextIterate F (x k) (H k)) hF.xStar) *
                ‖H k - hF.referenceInverse‖ +
              max α2 0 *
                inverseQuasiNewtonSigma (x k)
                  (inverseQuasiNewtonNextIterate F (x k) (H k)) hF.xStar := by
        have hraw := hsigma (x k) (H k) (H (k + 1)) (hinDom k) (hUpd k)
        have hmul :
            (1 +
                α1 *
                  inverseQuasiNewtonSigma (x k)
                    (inverseQuasiNewtonNextIterate F (x k) (H k)) hF.xStar) *
                ‖H k - hF.referenceInverse‖ ≤
              (1 +
                  max α1 0 *
                    inverseQuasiNewtonSigma (x k)
                      (inverseQuasiNewtonNextIterate F (x k) (H k)) hF.xStar) *
                ‖H k - hF.referenceInverse‖ := by
          exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
        linarith
      have hαεδ_half : (2 * max α1 0 * δ + max α2 0) * ε ≤ δ / 2 := by
        nlinarith
      have hαincrement :
          (2 * max α1 0 * δ + max α2 0) * (ε * (1 / 2 : ℝ) ^ k) ≤
            (δ / 2) * (1 / 2 : ℝ) ^ k := by
        calc
          (2 * max α1 0 * δ + max α2 0) * (ε * (1 / 2 : ℝ) ^ k)
              = ((2 * max α1 0 * δ + max α2 0) * ε) * (1 / 2 : ℝ) ^ k := by
                  ring
          _ ≤ (δ / 2) * (1 / 2 : ℝ) ^ k := by
                exact mul_le_mul_of_nonneg_right hαεδ_half hpow_nonneg
      have hHk_succ :
          ‖H (k + 1) - hF.referenceInverse‖ ≤
            2 * δ - δ * (1 / 2 : ℝ) ^ (k + 1) := by
        -- The inverse-side `σ`-term is controlled by the current dyadic iterate bound, so the
        -- inverse error gains the same one-step dyadic increment as in the additive branch.
        calc
          ‖H (k + 1) - hF.referenceInverse‖
              ≤ (1 +
                    max α1 0 *
                      inverseQuasiNewtonSigma (x k)
                        (inverseQuasiNewtonNextIterate F (x k) (H k)) hF.xStar) *
                    ‖H k - hF.referenceInverse‖ +
                  max α2 0 *
                    inverseQuasiNewtonSigma (x k)
                      (inverseQuasiNewtonNextIterate F (x k) (H k)) hF.xStar :=
                hHk_succ_raw
          _ = ‖H k - hF.referenceInverse‖ +
                (max α1 0 *
                    inverseQuasiNewtonSigma (x k)
                      (inverseQuasiNewtonNextIterate F (x k) (H k)) hF.xStar) *
                  ‖H k - hF.referenceInverse‖ +
                max α2 0 *
                  inverseQuasiNewtonSigma (x k)
                    (inverseQuasiNewtonNextIterate F (x k) (H k)) hF.xStar := by
                ring
          _ ≤ ‖H k - hF.referenceInverse‖ +
                (max α1 0 *
                    inverseQuasiNewtonSigma (x k)
                      (inverseQuasiNewtonNextIterate F (x k) (H k)) hF.xStar) * (2 * δ) +
                max α2 0 *
                  inverseQuasiNewtonSigma (x k)
                    (inverseQuasiNewtonNextIterate F (x k) (H k)) hF.xStar := by
                gcongr
          _ = ‖H k - hF.referenceInverse‖ +
                (2 * max α1 0 * δ + max α2 0) *
                  inverseQuasiNewtonSigma (x k)
                    (inverseQuasiNewtonNextIterate F (x k) (H k)) hF.xStar := by
                ring
          _ ≤ (2 * δ - δ * (1 / 2 : ℝ) ^ k) +
                (2 * max α1 0 * δ + max α2 0) * (ε * (1 / 2 : ℝ) ^ k) := by
                gcongr
          _ ≤ (2 * δ - δ * (1 / 2 : ℝ) ^ k) + (δ / 2) * (1 / 2 : ℝ) ^ k := by
                exact add_le_add_right hαincrement _
          _ = 2 * δ - δ * (1 / 2 : ℝ) ^ (k + 1) := by
                rw [pow_succ']
                ring
      exact ⟨hxnextD, hnext, hHk_succ⟩

/-- An additive or σ-controlled inverse update bound gives positive radii about the
selected zero and its reference inverse derivative. Every start within these radii
is admissible and invertible, admits an inverse quasi-Newton run, and every valid
run from that start converges linearly to the zero. -/
theorem exists_inverseSmallStart_convergence
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    (domU : Set (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))))
    (U : JacobianUpdateFunction (EuclideanSpace ℝ (Fin n)))
    (h_update :
      (∃ γ : ℝ,
        SatisfiesInverseAdditiveLocalUpdateBound U F hF.xStar hF.referenceInverse domU γ) ∨
      ∃ α₁ α₂ : ℝ,
        SatisfiesInverseSigmaLocalUpdateBound U F hF.xStar hF.referenceInverse domU α₁ α₂) :
    ∃ ε > 0, ∃ δ > 0,
      ∀ x0 : EuclideanSpace ℝ (Fin n), ∀ H0 : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
        ‖x0 - hF.xStar‖ < ε →
        ‖H0 - hF.referenceInverse‖ < δ →
          (x0, H0) ∈ domU ∧
            H0.IsInvertible ∧
              InverseJacobianQuasiNewtonSmallStartConvergence D F domU U hF.xStar x0 H0 := by
  let DFstar : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fderiv ℝ F hF.xStar
  let γF0 : ℝ := max hF.gamma 0
  let DFplus : ℝ := ‖DFstar‖ + 1
  have hγF0_nonneg : 0 ≤ γF0 := by
    simp [γF0]
  have hγF0_add_one_pos : 0 < γF0 + 1 := by
    linarith
  have hDFplus_pos : 0 < DFplus := by
    dsimp [DFplus]
    positivity
  have hDFstar_le_DFplus : ‖DFstar‖ ≤ DFplus := by
    dsimp [DFplus]
    nlinarith [norm_nonneg DFstar]
  have hDnhds : D ∈ nhds hF.xStar := hF.open_domain.mem_nhds hF.xStar_mem
  rcases Metric.mem_nhds_iff.mp hDnhds with ⟨ρD, hρD_pos, hball⟩
  rcases normBoundNearReferenceInverse hF with ⟨ρ, hρ_pos, ξ, hξ_pos, hNormBound⟩
  -- Both update bounds control the inverse approximations directly.
  rcases h_update with ⟨γu, hAdd⟩ | ⟨α1, α2, hSigma⟩
  · let γu0 : ℝ := max γu 0
    have hγu0_nonneg : 0 ≤ γu0 := by
      simp [γu0]
    let hSupport := hAdd.1
    have hAddBound :
        ∀ x H Hnext,
          (x, H) ∈ domU →
          Hnext ∈ U x H →
            ‖Hnext - hF.referenceInverse‖ ≤
              ‖H - hF.referenceInverse‖ +
                (γu / 2) *
                  (‖inverseQuasiNewtonNextIterate F x H - hF.xStar‖ + ‖x - hF.xStar‖) := by
      intro x H Hnext hx hHnext
      exact hAdd.2 hx hHnext
    rcases smallStartAdmissible_of_inverseSupport hF hSupport with
      ⟨εs, hεs_pos, δs, hδs_pos, hsmall⟩
    let δ : ℝ := min (δs / 2) (min (ρ / 4) (1 / (8 * DFplus)))
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      refine lt_min (half_pos hδs_pos) ?_
      refine lt_min ?_ ?_
      · nlinarith
      · positivity
    have hδ_le_δs_half : δ ≤ δs / 2 := by
      dsimp [δ]
      exact min_le_left _ _
    have hδ_lt_δs : δ < δs := by
      have hhalf_lt : δs / 2 < δs := by
        nlinarith
      exact lt_of_le_of_lt hδ_le_δs_half hhalf_lt
    have hδ_le_rho_quarter : δ ≤ ρ / 4 := by
      dsimp [δ]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ_le_inv : δ ≤ 1 / (8 * DFplus) := by
      dsimp [δ]
      exact le_trans (min_le_right _ _) (min_le_right _ _)
    have h2δ_lt_ρ : 2 * δ < ρ := by
      nlinarith
    let ε : ℝ :=
      min (εs / 2)
        (min (ρD / 2) (min (δ / (3 * γu0 + 1)) (1 / (4 * ξ * (γF0 + 1)))))
    have hε_pos : 0 < ε := by
      dsimp [ε]
      refine lt_min (half_pos hεs_pos) ?_
      refine lt_min (half_pos hρD_pos) ?_
      refine lt_min ?_ ?_
      · positivity
      · positivity
    have hε_le_εs_half : ε ≤ εs / 2 := by
      dsimp [ε]
      exact min_le_left _ _
    have hε_lt_εs : ε < εs := by
      have hhalf_lt : εs / 2 < εs := by
        nlinarith
      exact lt_of_le_of_lt hε_le_εs_half hhalf_lt
    have hε_le_ρD_half : ε ≤ ρD / 2 := by
      dsimp [ε]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hε_lt_ρD : ε < ρD := by
      have hhalf_lt : ρD / 2 < ρD := by
        nlinarith
      exact lt_of_le_of_lt hε_le_ρD_half hhalf_lt
    have hε_le_δratio : ε ≤ δ / (3 * γu0 + 1) := by
      dsimp [ε]
      exact le_trans (min_le_right _ _) <|
        le_trans (min_le_right _ _) (min_le_left _ _)
    have hε_le_inv : ε ≤ 1 / (4 * ξ * (γF0 + 1)) := by
      dsimp [ε]
      exact le_trans (min_le_right _ _) <|
        le_trans (min_le_right _ _) (min_le_right _ _)
    have hγuε : 3 * γu0 * ε ≤ 2 * δ := by
      have hden_pos : 0 < 3 * γu0 + 1 := by
        nlinarith
      have htmp : ε * (3 * γu0 + 1) ≤ δ := by
        exact (le_div_iff₀ hden_pos).mp hε_le_δratio
      nlinarith
    have hγpart :
        ξ * (γF0 * ε) ≤ 1 / 4 := by
      have hγF0ε : γF0 * ε ≤ (γF0 + 1) * ε := by
        nlinarith
      have hmain :
          (γF0 + 1) * ε ≤ (γF0 + 1) * (1 / (4 * ξ * (γF0 + 1))) := by
        exact mul_le_mul_of_nonneg_left hε_le_inv (by linarith)
      have hrewrite :
          (γF0 + 1) * (1 / (4 * ξ * (γF0 + 1))) = 1 / (4 * ξ) := by
        field_simp [hξ_pos.ne', hγF0_add_one_pos.ne']
      have htmp : γF0 * ε ≤ 1 / (4 * ξ) := by
        exact hγF0ε.trans (hmain.trans_eq hrewrite)
      have hmul : ξ * (γF0 * ε) ≤ ξ * (1 / (4 * ξ)) := by
        exact mul_le_mul_of_nonneg_left htmp (le_of_lt hξ_pos)
      have hξrewrite : ξ * (1 / (4 * ξ)) = 1 / 4 := by
        field_simp [hξ_pos.ne']
      exact hmul.trans_eq hξrewrite
    have hδpart : ‖DFstar‖ * (2 * δ) ≤ 1 / 4 := by
      have htwoδ :
          2 * δ ≤ 2 * (1 / (8 * DFplus)) := by
        exact mul_le_mul_of_nonneg_left hδ_le_inv (by positivity)
      have htwoδ' : 2 * δ ≤ 1 / (4 * DFplus) := by
        have hrewrite : 2 * (1 / (8 * DFplus)) = 1 / (4 * DFplus) := by
          field_simp [hDFplus_pos.ne']
          ring
        exact htwoδ.trans_eq hrewrite
      have hmul : ‖DFstar‖ * (2 * δ) ≤ ‖DFstar‖ * (1 / (4 * DFplus)) := by
        exact mul_le_mul_of_nonneg_left htwoδ' (norm_nonneg _)
      have hupper :
          ‖DFstar‖ * (1 / (4 * DFplus)) ≤ DFplus * (1 / (4 * DFplus)) := by
        exact mul_le_mul_of_nonneg_right hDFstar_le_DFplus (by positivity)
      have hrewrite : DFplus * (1 / (4 * DFplus)) = 1 / 4 := by
        field_simp [hDFplus_pos.ne']
      exact hmul.trans (hupper.trans_eq hrewrite)
    have hcontract :
        ξ * (γF0 * ε) + ‖DFstar‖ * (2 * δ) ≤ 1 / 2 := by
      nlinarith [hγpart, hδpart]
    refine ⟨ε, hε_pos, δ, hδ_pos, ?_⟩
    intro x0 H0 hx0 hH0
    have h0small := hsmall x0 H0 (lt_trans hx0 hε_lt_εs) (lt_trans hH0 hδ_lt_δs)
    rcases h0small with ⟨h0dom, hH0inv⟩
    have hLinear :
        ∀ A : InverseJacobianQuasiNewtonIteration D F domU U x0 H0,
          LinearlyConvergesTo A.x hF.xStar := by
      intro A
      have hOrbit :=
        inverseAdditiveUpdateOrbitInvariants hF hball hε_pos hε_lt_ρD hNormBound hAddBound
          h2δ_lt_ρ hγuε hcontract
            (x := A.x) (H := A.H)
            (by simpa [A.x_zero] using le_of_lt hx0)
            (by simpa [A.H_zero] using le_of_lt hH0)
            A.in_dom A.step_eq A.update_mem
      exact
        LinearlyConvergesTo.of_geometric_bound (q := 1 / 2) (le_of_lt hε_pos)
          (by constructor <;> norm_num) fun k ↦
            (hOrbit k).2.1
    have hExistsIteration :
        ∃ A : InverseJacobianQuasiNewtonIteration D F domU U x0 H0,
          LinearlyConvergesTo A.x hF.xStar := by
      rcases existsInverseOrbitInDomOfSupportedSmallStart hF hSupport h0dom hH0inv with
        ⟨x, H, hxzero, hHzero, hinDom, hInvAll, hStepAll, hUpdAll⟩
      have hIteratesMem : ∀ k : ℕ, x k ∈ D := by
        intro k
        exact (inverseAdditiveUpdateOrbitInvariants hF hball hε_pos hε_lt_ρD hNormBound
          hAddBound h2δ_lt_ρ hγuε hcontract
            (x := x) (H := H)
            (by simpa [hxzero] using le_of_lt hx0)
            (by simpa [hHzero] using le_of_lt hH0)
            hinDom hStepAll hUpdAll k).1
      let A : InverseJacobianQuasiNewtonIteration D F domU U x0 H0 :=
        { x := x
          H := H
          x_zero := hxzero
          H_zero := hHzero
          iterates_mem := hIteratesMem
          in_dom := hinDom
          step_eq := hStepAll
          update_mem := hUpdAll }
      exact ⟨A, hLinear A⟩
    exact ⟨h0dom, hH0inv, ⟨hExistsIteration, hLinear⟩⟩
  · let α10 : ℝ := max α1 0
    let α20 : ℝ := max α2 0
    have hα10_nonneg : 0 ≤ α10 := by
      simp [α10]
    have hα20_nonneg : 0 ≤ α20 := by
      simp [α20]
    let hSupport := hSigma.1
    have hSigmaBound :
        ∀ x H Hnext,
          (x, H) ∈ domU →
          Hnext ∈ U x H →
            ‖Hnext - hF.referenceInverse‖ ≤
              (1 + α1 * inverseQuasiNewtonSigma x (inverseQuasiNewtonNextIterate F x H)
                    hF.xStar) *
                ‖H - hF.referenceInverse‖ +
              α2 * inverseQuasiNewtonSigma x (inverseQuasiNewtonNextIterate F x H) hF.xStar := by
      intro x H Hnext hx hHnext
      exact hSigma.2 hx hHnext
    rcases smallStartAdmissible_of_inverseSupport hF hSupport with
      ⟨εs, hεs_pos, δs, hδs_pos, hsmall⟩
    let δ : ℝ := min (δs / 2) (min (ρ / 4) (1 / (8 * DFplus)))
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      refine lt_min (half_pos hδs_pos) ?_
      refine lt_min ?_ ?_
      · nlinarith
      · positivity
    have hδ_le_δs_half : δ ≤ δs / 2 := by
      dsimp [δ]
      exact min_le_left _ _
    have hδ_lt_δs : δ < δs := by
      have hhalf_lt : δs / 2 < δs := by
        nlinarith
      exact lt_of_le_of_lt hδ_le_δs_half hhalf_lt
    have hδ_le_inv : δ ≤ 1 / (8 * DFplus) := by
      dsimp [δ]
      exact le_trans (min_le_right _ _) (min_le_right _ _)
    have hδ_le_rho_quarter : δ ≤ ρ / 4 := by
      dsimp [δ]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    have h2δ_lt_ρ : 2 * δ < ρ := by
      nlinarith
    let ε : ℝ :=
      min (εs / 2)
        (min (ρD / 2)
          (min (δ / (2 * (2 * α10 * δ + α20 + 1))) (1 / (4 * ξ * (γF0 + 1)))))
    have hε_pos : 0 < ε := by
      dsimp [ε]
      refine lt_min (half_pos hεs_pos) ?_
      refine lt_min (half_pos hρD_pos) ?_
      refine lt_min ?_ ?_
      · positivity
      · positivity
    have hε_le_εs_half : ε ≤ εs / 2 := by
      dsimp [ε]
      exact min_le_left _ _
    have hε_lt_εs : ε < εs := by
      have hhalf_lt : εs / 2 < εs := by
        nlinarith
      exact lt_of_le_of_lt hε_le_εs_half hhalf_lt
    have hε_le_ρD_half : ε ≤ ρD / 2 := by
      dsimp [ε]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hε_lt_ρD : ε < ρD := by
      have hhalf_lt : ρD / 2 < ρD := by
        nlinarith
      exact lt_of_le_of_lt hε_le_ρD_half hhalf_lt
    have hε_le_δratio : ε ≤ δ / (2 * (2 * α10 * δ + α20 + 1)) := by
      dsimp [ε]
      exact le_trans (min_le_right _ _) <|
        le_trans (min_le_right _ _) (min_le_left _ _)
    have hε_le_inv : ε ≤ 1 / (4 * ξ * (γF0 + 1)) := by
      dsimp [ε]
      exact le_trans (min_le_right _ _) <|
        le_trans (min_le_right _ _) (min_le_right _ _)
    have hαεδ : 2 * (2 * α10 * δ + α20) * ε ≤ δ := by
      have hden_pos : 0 < 2 * (2 * α10 * δ + α20 + 1) := by
        positivity
      have htmp : ε * (2 * (2 * α10 * δ + α20 + 1)) ≤ δ := by
        exact (le_div_iff₀ hden_pos).mp hε_le_δratio
      nlinarith
    have hγpart :
        ξ * (γF0 * ε) ≤ 1 / 4 := by
      have hγF0ε : γF0 * ε ≤ (γF0 + 1) * ε := by
        nlinarith
      have hmain :
          (γF0 + 1) * ε ≤ (γF0 + 1) * (1 / (4 * ξ * (γF0 + 1))) := by
        exact mul_le_mul_of_nonneg_left hε_le_inv (by linarith)
      have hrewrite :
          (γF0 + 1) * (1 / (4 * ξ * (γF0 + 1))) = 1 / (4 * ξ) := by
        field_simp [hξ_pos.ne', hγF0_add_one_pos.ne']
      have htmp : γF0 * ε ≤ 1 / (4 * ξ) := by
        exact hγF0ε.trans (hmain.trans_eq hrewrite)
      have hmul : ξ * (γF0 * ε) ≤ ξ * (1 / (4 * ξ)) := by
        exact mul_le_mul_of_nonneg_left htmp (le_of_lt hξ_pos)
      have hξrewrite : ξ * (1 / (4 * ξ)) = 1 / 4 := by
        field_simp [hξ_pos.ne']
      exact hmul.trans_eq hξrewrite
    have hδpart : ‖DFstar‖ * (2 * δ) ≤ 1 / 4 := by
      have htwoδ :
          2 * δ ≤ 2 * (1 / (8 * DFplus)) := by
        exact mul_le_mul_of_nonneg_left hδ_le_inv (by positivity)
      have htwoδ' : 2 * δ ≤ 1 / (4 * DFplus) := by
        have hrewrite : 2 * (1 / (8 * DFplus)) = 1 / (4 * DFplus) := by
          field_simp [hDFplus_pos.ne']
          ring
        exact htwoδ.trans_eq hrewrite
      have hmul : ‖DFstar‖ * (2 * δ) ≤ ‖DFstar‖ * (1 / (4 * DFplus)) := by
        exact mul_le_mul_of_nonneg_left htwoδ' (norm_nonneg _)
      have hupper :
          ‖DFstar‖ * (1 / (4 * DFplus)) ≤ DFplus * (1 / (4 * DFplus)) := by
        exact mul_le_mul_of_nonneg_right hDFstar_le_DFplus (by positivity)
      have hrewrite : DFplus * (1 / (4 * DFplus)) = 1 / 4 := by
        field_simp [hDFplus_pos.ne']
      exact hmul.trans (hupper.trans_eq hrewrite)
    have hcontract :
        ξ * (γF0 * ε) + ‖DFstar‖ * (2 * δ) ≤ 1 / 2 := by
      nlinarith [hγpart, hδpart]
    refine ⟨ε, hε_pos, δ, hδ_pos, ?_⟩
    intro x0 H0 hx0 hH0
    have h0small := hsmall x0 H0 (lt_trans hx0 hε_lt_εs) (lt_trans hH0 hδ_lt_δs)
    rcases h0small with ⟨h0dom, hH0inv⟩
    have hLinear :
        ∀ A : InverseJacobianQuasiNewtonIteration D F domU U x0 H0,
          LinearlyConvergesTo A.x hF.xStar := by
      intro A
      have hOrbit :=
        inverseSigmaUpdateOrbitInvariants hF hball hε_pos hε_lt_ρD hNormBound hSigmaBound
          h2δ_lt_ρ hαεδ hcontract
            (x := A.x) (H := A.H)
            (by simpa [A.x_zero] using le_of_lt hx0)
            (by simpa [A.H_zero] using le_of_lt hH0)
            A.in_dom A.step_eq A.update_mem
      exact
        LinearlyConvergesTo.of_geometric_bound (q := 1 / 2) (le_of_lt hε_pos)
          (by constructor <;> norm_num) fun k ↦
            (hOrbit k).2.1
    have hExistsIteration :
        ∃ A : InverseJacobianQuasiNewtonIteration D F domU U x0 H0,
          LinearlyConvergesTo A.x hF.xStar := by
      rcases existsInverseOrbitInDomOfSupportedSmallStart hF hSupport h0dom hH0inv with
        ⟨x, H, hxzero, hHzero, hinDom, hInvAll, hStepAll, hUpdAll⟩
      have hIteratesMem : ∀ k : ℕ, x k ∈ D := by
        intro k
        exact (inverseSigmaUpdateOrbitInvariants hF hball hε_pos hε_lt_ρD hNormBound
          hSigmaBound h2δ_lt_ρ hαεδ hcontract
            (x := x) (H := H)
            (by simpa [hxzero] using le_of_lt hx0)
            (by simpa [hHzero] using le_of_lt hH0)
            hinDom hStepAll hUpdAll k).1
      let A : InverseJacobianQuasiNewtonIteration D F domU U x0 H0 :=
        { x := x
          H := H
          x_zero := hxzero
          H_zero := hHzero
          iterates_mem := hIteratesMem
          in_dom := hinDom
          step_eq := hStepAll
          update_mem := hUpdAll }
      exact ⟨A, hLinear A⟩
    exact ⟨h0dom, hH0inv, ⟨hExistsIteration, hLinear⟩⟩

/-- For a linearly convergent Jacobian quasi-Newton trajectory under either the additive or
the σ-controlled update bound, a subsequence of Jacobian approximation errors tending to
zero forces the whole error norm sequence to tend to zero. -/
theorem jacobianErrorNorm_tendsto_zero_of_subsequence
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {domU : Set (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))}
    {U : JacobianUpdateFunction (EuclideanSpace ℝ (Fin n))}
    (h_update :
      (∃ γu : ℝ,
        SatisfiesAdditiveLocalUpdateBound U F hF.xStar (fderiv ℝ F hF.xStar) domU γu) ∨
      ∃ α1 α2,
        SatisfiesSigmaLocalUpdateBound U F hF.xStar (fderiv ℝ F hF.xStar) domU α1 α2)
    {x0 : EuclideanSpace ℝ (Fin n)}
    {B0 : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (A : JacobianQuasiNewtonIteration D F domU U x0 B0)
    (hlinear : LinearlyConvergesTo A.x hF.xStar)
    (h_vanishing :
      HasSubsequenceTendstoTo (fun k ↦ ‖A.B k - fderiv ℝ F hF.xStar‖) 0) :
    Tendsto (fun k ↦ ‖A.B k - fderiv ℝ F hF.xStar‖) atTop (nhds 0) := by
  let e : ℕ → ℝ := fun k ↦ ‖A.x k - hF.xStar‖
  let σ : ℕ → ℝ := fun k ↦ quasiNewtonSigma F hF.xStar (A.x k) (A.B k)
  let a : ℕ → ℝ := fun k ↦ ‖A.B k - fderiv ℝ F hF.xStar‖
  rcases linearlyConvergesTo_tendsto_and_summableErrorNorm hlinear with ⟨_, he_sum⟩
  have hσ_nonneg : ∀ k, 0 ≤ σ k := by
    intro k
    dsimp [σ]
    rw [quasiNewtonSigma]
    exact le_trans (norm_nonneg _) (le_max_left _ _)
  have hσ_le : ∀ k, σ k ≤ e k + e (k + 1) := by
    intro k
    dsimp [σ, e]
    rw [A.step_eq k, quasiNewtonSigma]
    refine max_le_iff.mpr ?_
    constructor
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
  have he_shift_sum : Summable (fun k ↦ e (k + 1)) := (summable_nat_add_iff 1).2 he_sum
  have hσ_sum : Summable σ := by
    refine Summable.of_nonneg_of_le hσ_nonneg hσ_le ?_
    exact he_sum.add he_shift_sum
  rcases h_update with ⟨γu, hAdd⟩ | ⟨α1, α2, hSigma⟩
  · let γu0 : ℝ := max γu 0
    let v : ℕ → ℝ := fun k ↦ γu0 * σ k
    have ha_nonneg (k : ℕ) : 0 ≤ a k := norm_nonneg _
    have hv_nonneg : ∀ k, 0 ≤ v k := by
      intro k
      dsimp [v, γu0]
      exact mul_nonneg (by simp) (hσ_nonneg k)
    have hv_sum : Summable v := by
      dsimp [v, γu0]
      exact hσ_sum.mul_left (max γu 0)
    have hrec : ∀ k, a (k + 1) ≤ a k + v k := by
      intro k
      have hraw :=
        hAdd.2 (A.x k) (A.B k) (A.B (k + 1)) (A.in_dom k) (A.matrices_invertible k) (A.update_mem k)
      have hsigma_sum :
          ‖quasiNewtonNextIterate F (A.x k) (A.B k) - hF.xStar‖ + ‖A.x k - hF.xStar‖ ≤ 2 * σ k := by
        have hcur : ‖A.x k - hF.xStar‖ ≤ σ k := by
          dsimp [σ]
          rw [quasiNewtonSigma]
          exact le_max_left _ _
        have hnext : ‖quasiNewtonNextIterate F (A.x k) (A.B k) - hF.xStar‖ ≤ σ k := by
          dsimp [σ]
          rw [quasiNewtonSigma]
          exact le_max_right _ _
        nlinarith [hcur, hnext, hσ_nonneg k]
      have hfactor :
          (γu / 2) *
              (‖quasiNewtonNextIterate F (A.x k) (A.B k) - hF.xStar‖ + ‖A.x k - hF.xStar‖) ≤
            γu0 * σ k := by
        have hs_nonneg :
            0 ≤
              ‖quasiNewtonNextIterate F (A.x k) (A.B k) - hF.xStar‖ + ‖A.x k - hF.xStar‖ := by
          positivity
        have hγhalf :
            γu / 2 ≤ γu0 / 2 := by
          dsimp [γu0]
          nlinarith [le_max_left γu 0]
        have hγu0_nonneg : 0 ≤ γu0 := by
          dsimp [γu0]
          simp
        calc
          (γu / 2) *
              (‖quasiNewtonNextIterate F (A.x k) (A.B k) - hF.xStar‖ + ‖A.x k - hF.xStar‖)
              ≤ (γu0 / 2) *
                  (‖quasiNewtonNextIterate F (A.x k) (A.B k) - hF.xStar‖ + ‖A.x k - hF.xStar‖) := by
                    exact mul_le_mul_of_nonneg_right hγhalf hs_nonneg
          _ ≤ (γu0 / 2) * (2 * σ k) := by
                exact mul_le_mul_of_nonneg_left hsigma_sum (by positivity)
          _ = γu0 * σ k := by ring
      calc
        a (k + 1) ≤ a k +
            (γu / 2) *
              (‖quasiNewtonNextIterate F (A.x k) (A.B k) - hF.xStar‖ + ‖A.x k - hF.xStar‖) := by
              simpa [a] using hraw
        _ ≤ a k + v k := by
              simpa [v] using add_le_add_left hfactor (a k)
    obtain ⟨φ, hφ, hφzero⟩ := h_vanishing.exists_subseq_tendsto
    exact ADMM.ConvergenceProof.energy_tendsto_zero_of_subsequence
      ha_nonneg hv_nonneg hv_sum hrec hφ hφzero
  · let α10 : ℝ := max α1 0
    let α20 : ℝ := max α2 0
    let u : ℕ → ℝ := fun k ↦ α10 * σ k
    let v : ℕ → ℝ := fun k ↦ α20 * σ k
    have ha_nonneg (k : ℕ) : 0 ≤ a k := norm_nonneg _
    have hu_nonneg : ∀ k, 0 ≤ u k := by
      intro k
      dsimp [u, α10]
      exact mul_nonneg (by simp) (hσ_nonneg k)
    have hv_nonneg : ∀ k, 0 ≤ v k := by
      intro k
      dsimp [v, α20]
      exact mul_nonneg (by simp) (hσ_nonneg k)
    have hu_sum : Summable u := by
      dsimp [u, α10]
      exact hσ_sum.mul_left (max α1 0)
    have hv_sum : Summable v := by
      dsimp [v, α20]
      exact hσ_sum.mul_left (max α2 0)
    have hrec : ∀ k, a (k + 1) ≤ (1 + u k) * a k + v k := by
      intro k
      have hraw :=
        hSigma.2 (A.x k) (A.B k) (A.B (k + 1)) (A.in_dom k) (A.matrices_invertible k)
          (A.update_mem k)
      have hsigma_nonneg : 0 ≤ σ k := hσ_nonneg k
      have ha_nonneg_k : 0 ≤ a k := ha_nonneg k
      have hcoeff :
          (1 + α1 * σ k) * a k + α2 * σ k ≤ (1 + α10 * σ k) * a k + α20 * σ k := by
        have hcoef_le : 1 + α1 * σ k ≤ 1 + α10 * σ k := by
          dsimp [α10]
          nlinarith [hsigma_nonneg, le_max_left α1 0]
        have hterm1 : (1 + α1 * σ k) * a k ≤ (1 + α10 * σ k) * a k := by
          exact mul_le_mul_of_nonneg_right hcoef_le ha_nonneg_k
        have hterm2 : α2 * σ k ≤ α20 * σ k := by
          dsimp [α20]
          nlinarith [hsigma_nonneg, le_max_left α2 0]
        exact add_le_add hterm1 hterm2
      -- Replace possibly negative coefficients by their nonnegative parts.
      calc
        a (k + 1) ≤ (1 + α1 * σ k) * a k + α2 * σ k := by
              simpa [a, σ] using hraw
        _ ≤ (1 + u k) * a k + v k := by
              dsimp [u, v]
              simpa [α10, α20] using hcoeff
    simpa [a] using
      Real.tendsto_zero_of_subsequence_of_summable_affine_error ha_nonneg hu_nonneg hv_nonneg hrec hu_sum
        hv_sum h_vanishing

end QuasiNewton

variable {n : ℕ}

/-- Under either the additive or the σ-controlled update bound and the fixed-start linear
convergence guarantee, a Jacobian quasi-Newton trajectory whose Jacobian approximation
errors have a subsequence tending to zero converges Q-superlinearly to `hF.xStar`. -/
theorem JacobianQuasiNewtonSmallStartConvergence.qSuperlinear_of_jacobianErrorSubseq
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {domU : Set (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))}
    {U : JacobianUpdateFunction (EuclideanSpace ℝ (Fin n))}
    (h_update :
      (∃ γu : ℝ,
        SatisfiesAdditiveLocalUpdateBound U F hF.xStar (fderiv ℝ F hF.xStar) domU γu) ∨
      ∃ α1 α2,
        SatisfiesSigmaLocalUpdateBound U F hF.xStar (fderiv ℝ F hF.xStar) domU α1 α2)
    {x0 : EuclideanSpace ℝ (Fin n)}
    {B0 : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hsmall :
      JacobianQuasiNewtonSmallStartConvergence D F domU U hF.xStar x0 B0)
    (A : JacobianQuasiNewtonIteration D F domU U x0 B0)
    (h_vanishing :
      HasSubsequenceTendstoTo (fun k ↦ ‖A.B k - fderiv ℝ F hF.xStar‖) 0) :
    HasQSuperlinearConvergenceTo A.x hF.xStar := by
  let DFstar : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := fderiv ℝ F hF.xStar
  have hlinear : LinearlyConvergesTo A.x hF.xStar := hsmall.linear A
  have hx_tendsto : Tendsto A.x atTop (nhds hF.xStar) :=
    (linearlyConvergesTo_tendsto_and_summableErrorNorm hlinear).1
  have hJacobian_tendsto :
      Tendsto (fun k ↦ ‖A.B k - DFstar‖) atTop (nhds 0) := by
    simpa [DFstar] using
      QuasiNewton.jacobianErrorNorm_tendsto_zero_of_subsequence hF h_update A hlinear h_vanishing
  have hSecant_nonneg :
      ∀ᶠ k in atTop, 0 ≤ quasiNewtonSecantErrorRatio F hF.xStar A.B A.x k := by
    exact Eventually.of_forall fun k ↦ by
      rw [quasiNewtonSecantErrorRatio_apply]
      exact div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hSecant_bound :
      ∀ᶠ k in atTop,
        quasiNewtonSecantErrorRatio F hF.xStar A.B A.x k ≤ ‖A.B k - DFstar‖ := by
    exact Eventually.of_forall (quasiNewtonSecantErrorRatio_le_opNorm_error F hF.xStar A.B A.x)
  have hSecant_tendsto :
      Tendsto (quasiNewtonSecantErrorRatio F hF.xStar A.B A.x) atTop (nhds 0) := by
    -- The secant ratio is squeezed by the Jacobian-error norm sequence.
    exact squeeze_zero' hSecant_nonneg hSecant_bound hJacobian_tendsto
  have hStep :
      ∀ k : ℕ, A.x (k + 1) = A.x k - (A.B k).inverse (F (A.x k)) := by
    intro k
    simpa [quasiNewtonNextIterate] using A.step_eq k
  exact
    (quasiNewton_superlinear_iff_secantErrorRatio_tendsto_zero F hF A.B A.x
      A.matrices_invertible hStep A.iterates_mem hx_tendsto).2 hSecant_tendsto

/-- Under the local quasi-Newton assumptions and either the additive or the σ-controlled
Jacobian update bound, there are positive starting radii around the selected zero and its
derivative. Every initial pair within these radii admits a trajectory and all such
trajectories converge linearly. Any such trajectory whose Jacobian approximation errors
have a subsequence tending to zero converges Q-superlinearly to the selected zero. -/
theorem QuasiNewton.smallStart_qSuperlinear_of_jacobianErrorSubseq
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    (domU : Set (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))))
    (U : JacobianUpdateFunction (EuclideanSpace ℝ (Fin n)))
    (h_update :
      (∃ γu : ℝ,
        SatisfiesAdditiveLocalUpdateBound U F hF.xStar (fderiv ℝ F hF.xStar) domU γu) ∨
      ∃ α1 α2,
        SatisfiesSigmaLocalUpdateBound U F hF.xStar (fderiv ℝ F hF.xStar) domU α1 α2) :
    ∃ ε > 0, ∃ δ > 0, ∀ x0 B0,
      ‖x0 - hF.xStar‖ < ε →
      ‖B0 - fderiv ℝ F hF.xStar‖ < δ →
      JacobianQuasiNewtonSmallStartConvergence D F domU U hF.xStar x0 B0 ∧
        ∀ A : JacobianQuasiNewtonIteration D F domU U x0 B0,
          HasSubsequenceTendstoTo (fun k ↦ ‖A.B k - fderiv ℝ F hF.xStar‖) 0 →
            HasQSuperlinearConvergenceTo A.x hF.xStar := by
  rcases
      QuasiNewton.smallStartConvergence_of_update_bound D F hF domU U h_update with
    ⟨ε, hε, δ, hδ, hsmall⟩
  refine ⟨ε, hε, δ, hδ, ?_⟩
  intro x0 B0 hx0 hB0
  refine ⟨hsmall x0 B0 hx0 hB0, ?_⟩
  intro A h_vanishing
  exact
    JacobianQuasiNewtonSmallStartConvergence.qSuperlinear_of_jacobianErrorSubseq
      hF h_update (hsmall x0 B0 hx0 hB0) A h_vanishing

variable {n : ℕ}

namespace InverseJacobianQuasiNewtonSmallStartConvergence

/-- Under an additive or σ-controlled inverse update bound, every sufficiently small
start about the selected zero and its reference inverse derivative admits an inverse
quasi-Newton run, and every valid run from that start converges linearly to the zero. -/
theorem ofUpdateCondition
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    (domU : Set (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))))
    (U : JacobianUpdateFunction (EuclideanSpace ℝ (Fin n)))
    (h_update :
      (∃ γ : ℝ,
        SatisfiesInverseAdditiveLocalUpdateBound U F hF.xStar hF.referenceInverse domU γ) ∨
      ∃ α₁ α₂ : ℝ,
        SatisfiesInverseSigmaLocalUpdateBound U F hF.xStar hF.referenceInverse domU α₁ α₂) :
    ∃ ε > 0, ∃ δ > 0,
      ∀ x0 : EuclideanSpace ℝ (Fin n), ∀ H0 : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
        ‖x0 - hF.xStar‖ < ε →
        ‖H0 - hF.referenceInverse‖ < δ →
          InverseJacobianQuasiNewtonSmallStartConvergence D F domU U hF.xStar x0 H0 := by
  rcases QuasiNewton.exists_inverseSmallStart_convergence hF domU U h_update with ⟨ε, hε, δ, hδ, hsmall⟩
  refine ⟨ε, hε, δ, hδ, ?_⟩
  intro x0 H0 hx0 hH0
  exact (hsmall x0 H0 hx0 hH0).2.2

/-- Under an additive or σ-controlled inverse update bound, a valid inverse quasi-Newton
run with the fixed-start linear convergence guarantee and an invertible initial approximation
converges Q-superlinearly to `hF.xStar` if its inverse-approximation error norms have a
subsequence tending to zero. -/
theorem qSuperlinear_of_inverseErrorSubseq
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {domU : Set (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)))}
    {U : JacobianUpdateFunction (EuclideanSpace ℝ (Fin n))}
    {x0 : EuclideanSpace ℝ (Fin n)} {H0 : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (h_update :
      (∃ γ : ℝ,
        SatisfiesInverseAdditiveLocalUpdateBound U F hF.xStar hF.referenceInverse domU γ) ∨
      ∃ α₁ α₂ : ℝ,
        SatisfiesInverseSigmaLocalUpdateBound U F hF.xStar hF.referenceInverse domU α₁ α₂)
    (hsmall :
      InverseJacobianQuasiNewtonSmallStartConvergence D F domU U hF.xStar x0 H0)
    (hH0inv : H0.IsInvertible)
    (A : InverseJacobianQuasiNewtonIteration D F domU U x0 H0)
    (h_vanishing :
      HasSubsequenceTendstoTo (fun k ↦ ‖A.H k - hF.referenceInverse‖) 0) :
    HasQSuperlinearConvergenceTo A.x hF.xStar := by
  let e : ℕ → ℝ := fun k ↦ ‖A.x k - hF.xStar‖
  let σ : ℕ → ℝ := fun k ↦ inverseQuasiNewtonSigma (A.x k) (A.x (k + 1)) hF.xStar
  let a : ℕ → ℝ := fun k ↦ ‖A.H k - hF.referenceInverse‖
  let DFstar : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := fderiv ℝ F hF.xStar
  have hlinear : LinearlyConvergesTo A.x hF.xStar := hsmall.linear A
  rcases linearlyConvergesTo_tendsto_and_summableErrorNorm hlinear with ⟨hx_tendsto, he_sum⟩
  have hσ_nonneg : ∀ k, 0 ≤ σ k := by
    intro k
    dsimp [σ]
    rw [inverseQuasiNewtonSigma]
    exact le_trans (norm_nonneg _) (le_max_left _ _)
  have hσ_le : ∀ k, σ k ≤ e k + e (k + 1) := by
    intro k
    dsimp [σ, e]
    rw [inverseQuasiNewtonSigma]
    refine max_le_iff.mpr ?_
    constructor
    · exact le_add_of_nonneg_right (norm_nonneg _)
    · exact le_add_of_nonneg_left (norm_nonneg _)
  have he_shift_sum : Summable (fun k ↦ e (k + 1)) := (summable_nat_add_iff 1).2 he_sum
  have hσ_sum : Summable σ := by
    refine Summable.of_nonneg_of_le hσ_nonneg hσ_le ?_
    exact he_sum.add he_shift_sum
  have ha_tendsto : Tendsto a atTop (nhds 0) := by
    rcases h_update with ⟨γu, hAdd⟩ | ⟨α1, α2, hSigma⟩
    · let γu0 : ℝ := max γu 0
      let v : ℕ → ℝ := fun k ↦ γu0 * σ k
      have ha_nonneg : ∀ k, 0 ≤ a k := by
        intro k
        dsimp [a]
        exact norm_nonneg _
      have hv_nonneg : ∀ k, 0 ≤ v k := by
        intro k
        dsimp [v, γu0]
        exact mul_nonneg (by simp) (hσ_nonneg k)
      have hv_sum : Summable v := by
        dsimp [v, γu0]
        exact hσ_sum.mul_left (max γu 0)
      have hrec : ∀ k, a (k + 1) ≤ a k + v k := by
        intro k
        have hraw := hAdd.2 (A.in_dom k) (A.update_mem k)
        have hsigma_sum : e (k + 1) + e k ≤ 2 * σ k := by
          have hcur : e k ≤ σ k := by
            dsimp [e, σ]
            rw [inverseQuasiNewtonSigma]
            exact le_max_left _ _
          have hnext : e (k + 1) ≤ σ k := by
            dsimp [e, σ]
            rw [inverseQuasiNewtonSigma]
            exact le_max_right _ _
          nlinarith [hcur, hnext, hσ_nonneg k]
        have hfactor : (γu / 2) * (e (k + 1) + e k) ≤ v k := by
          have hs_nonneg : 0 ≤ e (k + 1) + e k := by
            positivity
          have hγhalf : γu / 2 ≤ γu0 / 2 := by
            dsimp [γu0]
            nlinarith [le_max_left γu 0]
          calc
            (γu / 2) * (e (k + 1) + e k) ≤ (γu0 / 2) * (e (k + 1) + e k) := by
                  exact mul_le_mul_of_nonneg_right hγhalf hs_nonneg
            _ ≤ (γu0 / 2) * (2 * σ k) := by
                  exact mul_le_mul_of_nonneg_left hsigma_sum (by positivity)
            _ = v k := by
                  dsimp [v]
                  ring
        -- Apply additive control to the inverse-Jacobian error norm itself.
        calc
          a (k + 1) ≤ a k + (γu / 2) * (e (k + 1) + e k) := by
                simpa [a, e, A.step_eq k] using hraw
          _ ≤ a k + v k := by
                simpa [add_comm, add_left_comm, add_assoc] using add_le_add_left hfactor (a k)
      obtain ⟨φ, hφ, hφzero⟩ := h_vanishing.exists_subseq_tendsto
      exact ADMM.ConvergenceProof.energy_tendsto_zero_of_subsequence
        ha_nonneg hv_nonneg hv_sum hrec hφ hφzero
    · let α10 : ℝ := max α1 0
      let α20 : ℝ := max α2 0
      let u : ℕ → ℝ := fun k ↦ α10 * σ k
      let v : ℕ → ℝ := fun k ↦ α20 * σ k
      have ha_nonneg : ∀ k, 0 ≤ a k := by
        intro k
        dsimp [a]
        exact norm_nonneg _
      have hu_nonneg : ∀ k, 0 ≤ u k := by
        intro k
        dsimp [u, α10]
        exact mul_nonneg (by simp) (hσ_nonneg k)
      have hv_nonneg : ∀ k, 0 ≤ v k := by
        intro k
        dsimp [v, α20]
        exact mul_nonneg (by simp) (hσ_nonneg k)
      have hu_sum : Summable u := by
        dsimp [u, α10]
        exact hσ_sum.mul_left (max α1 0)
      have hv_sum : Summable v := by
        dsimp [v, α20]
        exact hσ_sum.mul_left (max α2 0)
      have hrec : ∀ k, a (k + 1) ≤ (1 + u k) * a k + v k := by
        intro k
        have hraw := hSigma.2 (A.in_dom k) (A.update_mem k)
        have hsigma_nonneg : 0 ≤ σ k := hσ_nonneg k
        have ha_nonneg_k : 0 ≤ a k := ha_nonneg k
        have hcoeff :
            (1 + α1 * σ k) * a k + α2 * σ k ≤ (1 + α10 * σ k) * a k + α20 * σ k := by
          have hcoef_le : 1 + α1 * σ k ≤ 1 + α10 * σ k := by
            dsimp [α10]
            nlinarith [hsigma_nonneg, le_max_left α1 0]
          have hterm1 : (1 + α1 * σ k) * a k ≤ (1 + α10 * σ k) * a k := by
            exact mul_le_mul_of_nonneg_right hcoef_le ha_nonneg_k
          have hterm2 : α2 * σ k ≤ α20 * σ k := by
            dsimp [α20]
            nlinarith [hsigma_nonneg, le_max_left α2 0]
          exact add_le_add hterm1 hterm2
        -- Replace the raw coefficients by their nonnegative parts before using the generic
        -- `σ`-control convergence lemma.
        calc
          a (k + 1) ≤ (1 + α1 * σ k) * a k + α2 * σ k := by
                simpa [a, σ, A.step_eq k] using hraw
          _ ≤ (1 + u k) * a k + v k := by
                dsimp [u, v]
                simpa [α10, α20] using hcoeff
      exact
        Real.tendsto_zero_of_subsequence_of_summable_affine_error ha_nonneg hu_nonneg hv_nonneg hrec
          hu_sum hv_sum h_vanishing
  have hSupport :
      SupportsLocalWellDefinedInverseJacobianIteration U F hF.xStar hF.referenceInverse domU := by
    rcases h_update with ⟨γ, hAdd⟩ | ⟨α₁, α₂, hSigma⟩
    · exact hAdd.1
    · exact hSigma.1
  have hInvertibleAll : ∀ k : ℕ, (A.H k).IsInvertible := by
    intro k
    induction k with
    | zero =>
        simpa [A.H_zero] using hH0inv
    | succ k hk =>
        exact (hSupport.2.2 (A.x k) (A.H k) (A.H (k + 1)) (A.in_dom k) hk (A.update_mem k)).1
  let AJ := A.toJacobian hInvertibleAll
  have hInverseContinuous :
      ContinuousAt (fun H : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ↦ H.inverse) hF.referenceInverse := by
    exact
      (ContinuousLinearMap.IsInvertible.inverse hF.fderiv_isInvertible
        |>.contDiffAt_map_inverse (𝕜 := ℝ) (n := 1)).continuousAt
  have hH_tendsto : Tendsto A.H atTop (nhds hF.referenceInverse) := by
    exact (tendsto_iff_norm_sub_tendsto_zero).2 <| by simpa [a] using ha_tendsto
  have hInv_tendsto :
      Tendsto (fun k ↦ (A.H k).inverse) atTop (nhds hF.referenceInverse.inverse) := by
    exact hInverseContinuous.tendsto.comp hH_tendsto
  have hRefInv : hF.referenceInverse.inverse = DFstar := by
    simp [DFstar, HasQuasiNewtonLocalConvergenceAssumptions.referenceInverse,
      ContinuousLinearMap.IsInvertible.inverse_inverse hF.fderiv_isInvertible]
  have hJacobian_tendsto :
      Tendsto (fun k ↦ ‖AJ.B k - DFstar‖) atTop (nhds 0) := by
    have hB_tendsto_raw :
        Tendsto (fun k ↦ (A.H k).inverse) atTop (nhds DFstar) := by
      simpa [hRefInv] using hInv_tendsto
    have hB_tendsto : Tendsto AJ.B atTop (nhds DFstar) := by
      change Tendsto (fun k ↦ (A.H k).inverse) atTop (nhds DFstar)
      exact hB_tendsto_raw
    exact (tendsto_iff_norm_sub_tendsto_zero).1 hB_tendsto
  have hSecant_nonneg :
      ∀ᶠ k in atTop, 0 ≤ quasiNewtonSecantErrorRatio F hF.xStar AJ.B AJ.x k := by
    exact Eventually.of_forall fun k ↦ by
      rw [quasiNewtonSecantErrorRatio_apply]
      exact div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hSecant_bound :
      ∀ᶠ k in atTop, quasiNewtonSecantErrorRatio F hF.xStar AJ.B AJ.x k ≤ ‖AJ.B k - DFstar‖ := by
    exact Eventually.of_forall (quasiNewtonSecantErrorRatio_le_opNorm_error F hF.xStar AJ.B AJ.x)
  have hSecant_tendsto :
      Tendsto (quasiNewtonSecantErrorRatio F hF.xStar AJ.B AJ.x) atTop (nhds 0) := by
    -- The transported Jacobian error sequence bounds the secant-error ratio from above.
    exact squeeze_zero' hSecant_nonneg hSecant_bound hJacobian_tendsto
  have hStep : ∀ k : ℕ, AJ.x (k + 1) = AJ.x k - (AJ.B k).inverse (F (AJ.x k)) := by
    intro k
    simpa [quasiNewtonNextIterate] using AJ.step_eq k
  -- Apply the secant-ratio characterization of `Q`-superlinear convergence.
  have hSuperAJ : HasQSuperlinearConvergenceTo AJ.x hF.xStar := by
    exact
      (quasiNewton_superlinear_iff_secantErrorRatio_tendsto_zero F hF AJ.B AJ.x
        AJ.matrices_invertible hStep AJ.iterates_mem hx_tendsto).2 hSecant_tendsto
  change HasQSuperlinearConvergenceTo AJ.x hF.xStar
  exact hSuperAJ

end InverseJacobianQuasiNewtonSmallStartConvergence

/-- Under an additive or σ-controlled inverse update bound, there are positive starting radii
about `hF.xStar` and its inverse derivative. Each initial pair within these radii admits an
inverse quasi-Newton run and every valid run from it converges linearly. Each such run whose
inverse-approximation error norms have a subsequence tending to zero converges Q-superlinearly
to `hF.xStar`. -/
theorem QuasiNewton.smallStart_qSuperlinear_of_inverseErrorSubseq
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    (domU : Set (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))))
    (U : JacobianUpdateFunction (EuclideanSpace ℝ (Fin n)))
    (h_update :
      (∃ γ : ℝ,
        SatisfiesInverseAdditiveLocalUpdateBound U F hF.xStar hF.referenceInverse domU γ) ∨
      ∃ α₁ α₂ : ℝ,
        SatisfiesInverseSigmaLocalUpdateBound U F hF.xStar hF.referenceInverse domU α₁ α₂) :
    ∃ ε > 0, ∃ δ > 0,
      ∀ x0 : EuclideanSpace ℝ (Fin n), ∀ H0 : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
        ‖x0 - hF.xStar‖ < ε →
        ‖H0 - hF.referenceInverse‖ < δ →
          InverseJacobianQuasiNewtonSmallStartConvergence D F domU U hF.xStar x0 H0 ∧
            ∀ A : InverseJacobianQuasiNewtonIteration D F domU U x0 H0,
              HasSubsequenceTendstoTo (fun k ↦ ‖A.H k - hF.referenceInverse‖) 0 →
                HasQSuperlinearConvergenceTo A.x hF.xStar := by
  rcases QuasiNewton.exists_inverseSmallStart_convergence hF domU U h_update with
    ⟨ε, hε, δ, hδ, hsmall⟩
  refine ⟨ε, hε, δ, hδ, ?_⟩
  intro x0 H0 hx0 hH0
  rcases hsmall x0 H0 hx0 hH0 with ⟨_, hH0inv, hconv⟩
  refine ⟨hconv, ?_⟩
  intro A h_vanishing
  exact
    InverseJacobianQuasiNewtonSmallStartConvergence.qSuperlinear_of_inverseErrorSubseq
      hF h_update hconv hH0inv A
      h_vanishing

namespace JacobianQuasiNewtonSmallStartConvergence

/-- An additive or σ-controlled inverse update bound yields small-start linear convergence
for the Jacobian iteration on the domain and rule induced by inversion, starting at
the same point and the inverse of the initial inverse approximation. -/
theorem ofInverseUpdateCondition
    {D : Set (EuclideanSpace ℝ (Fin n))} {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    (domU : Set (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))))
    (U : JacobianUpdateFunction (EuclideanSpace ℝ (Fin n)))
    (h_update :
      (∃ γ : ℝ,
        SatisfiesInverseAdditiveLocalUpdateBound U F hF.xStar hF.referenceInverse domU γ) ∨
      ∃ α₁ α₂ : ℝ,
        SatisfiesInverseSigmaLocalUpdateBound U F hF.xStar hF.referenceInverse domU α₁ α₂) :
    ∃ ε > 0, ∃ δ > 0,
      ∀ x0 : EuclideanSpace ℝ (Fin n), ∀ H0 : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)),
        ‖x0 - hF.xStar‖ < ε →
        ‖H0 - hF.referenceInverse‖ < δ →
          JacobianQuasiNewtonSmallStartConvergence D F (jacobianDomOfInverse domU)
            (jacobianUpdateOfInverse U) hF.xStar x0 H0.inverse := by
  rcases QuasiNewton.exists_inverseSmallStart_convergence hF domU U h_update with
    ⟨ε, hε, δ, hδ, hsmall⟩
  refine ⟨ε, hε, δ, hδ, ?_⟩
  intro x0 H0 hx0 hH0
  rcases hsmall x0 H0 hx0 hH0 with ⟨_, hH0inv, hconv⟩
  have hSupport :
      SupportsLocalWellDefinedInverseJacobianIteration U F hF.xStar hF.referenceInverse domU := by
    rcases h_update with ⟨γ, hAdd⟩ | ⟨α₁, α₂, hSigma⟩
    · exact hAdd.1
    · exact hSigma.1
  have hInvertibleAll :
      ∀ A : InverseJacobianQuasiNewtonIteration D F domU U x0 H0, ∀ k : ℕ,
        (A.H k).IsInvertible := by
    intro A k
    induction k with
    | zero =>
        -- The small-start admissibility clause supplies the initial invertibility.
        simpa [A.H_zero] using hH0inv
    | succ k hk =>
        -- The support hypothesis propagates invertibility through every admissible update.
        exact (hSupport.2.2 (A.x k) (A.H k) (A.H (k + 1)) (A.in_dom k) hk (A.update_mem k)).1
  exact hconv.toJacobian hInvertibleAll

end JacobianQuasiNewtonSmallStartConvergence
