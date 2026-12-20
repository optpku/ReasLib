/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convergence.Majorant
public import ReasLib.Optimization.LineSearch.HessianBoundedDecrease
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import ReasLib.Optimization.Optimality.LocalHessian
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local linear error bounds for exact line search

Suppose exact line-search iterates converge to a local minimizer, the
directions at nonstationary iterates stay uniformly acute relative to the
negative gradient, and the local Hessian has a positive lower bound and
finite upper bound. The norm errors then admit a nonnegative scalar
majorant that converges Q-linearly to zero, giving at least R-linear
convergence of the iterates.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 2.
-/

public section

open Filter
open scoped Gradient

namespace LineSearch

variable {Point : Type*} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point]
    [CompleteSpace Point]

/-- For exact nonnegative-ray line-search iterates converging to a local minimizer,
a uniform positive angle margin at nonstationary iterates and local positive lower
and finite upper Hessian bounds yield a global nonnegative scalar majorant of the
norm errors that converges `Q`-linearly to zero. -/
theorem exists_qLinearMajorant_of_exact
    (f : Point → ℝ) (x d : ℕ → Point) (α : ℕ → ℝ) (xStar : Point) (ε m M μ : ℝ)
    (h_descent : ∀ k : ℕ, ∇ f (x k) ≠ 0 → IsDescentDirectionAt f (x k) (d k))
    (h_exactLineSearch : ∀ k : ℕ, IsExactLineSearchStepOnNonnegativeRay f (x k) (d k) (α k))
    (h_update : ∀ k : ℕ, x (k + 1) = x k + α k • d k)
    (h_hasGradientAt : ∀ k : ℕ, HasGradientAt f (∇ f (x k)) (x k))
    (h_tendsto : Tendsto x atTop (nhds xStar))
    (h_localMin : IsLocalMin f xStar)
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, ∇ f (x k) ≠ 0 →
        InnerProductGeometry.angle (d k) (-(∇ f (x k))) ≤ Real.pi / 2 - μ)
    (hε : 0 < ε)
    (hC2 : ContDiffOn ℝ 2 f (Metric.ball xStar ε))
    (hm : 0 < m)
    (h_hessianLower :
      ∀ ⦃z : Point⦄, z ∈ Metric.ball xStar ε → ∀ y : Point,
        m * ‖y‖ ^ (2 : ℕ) ≤ inner ℝ y ((fderiv ℝ (∇ f) z) y))
    (h_hessianUpper :
      ∀ ⦃z : Point⦄, z ∈ Metric.ball xStar ε → ∀ y : Point,
        inner ℝ y ((fderiv ℝ (∇ f) z) y) ≤ M * ‖y‖ ^ (2 : ℕ)) :
    ∃ q : ℕ → ℝ, IsNonnegErrorMajorant x xStar q ∧ HasQLinearConvergenceTo q 0 := by
  have hballEvent : ∀ᶠ k in atTop, x k ∈ Metric.ball xStar ε :=
    h_tendsto.eventually (Metric.ball_mem_nhds xStar hε)
  rcases eventually_atTop.1 hballEvent with ⟨N, hNball⟩
  by_cases hstationaryTail : ∀ k ≥ N, ∇ f (x k) = 0
  · -- If the tail gradients vanish in the ball, the tail is exactly `xStar`.
    have htail :
        ∀ n : ℕ, ‖x (N + n) - xStar‖ ≤ (0 : ℝ) * ((1 / 2 : ℝ) ^ n) := by
      intro n
      have hxBall : x (N + n) ∈ Metric.ball xStar ε :=
        hNball (N + n) (Nat.le_add_right N n)
      have hgrad0 : ∇ f (x (N + n)) = 0 :=
        hstationaryTail (N + n) (Nat.le_add_right N n)
      have hgradLower :
          m * ‖x (N + n) - xStar‖ ≤ ‖∇ f (x (N + n))‖ :=
        ReasLib.Optimization.Optimality.norm_gradient_ge_of_hessian_lower_bound
          (f := f) (xStar := xStar) (ε := ε) h_localMin hC2 (x (N + n)) m
          (fun z hz y ↦ h_hessianLower hz y) hxBall
      have hnorm_zero : ‖x (N + n) - xStar‖ = 0 := by
        have : m * ‖x (N + n) - xStar‖ ≤ 0 := by
          simpa [hgrad0] using hgradLower
        have hnorm_nonneg : 0 ≤ ‖x (N + n) - xStar‖ := norm_nonneg _
        nlinarith [hm, hnorm_nonneg]
      simp [hnorm_zero]
    exact
      existsNonnegQLinearMajorant_of_tailGeometricBound x xStar (N := N) (K := 0) (β := 1 / 2) (by norm_num) (by norm_num) (by norm_num) htail
  · -- Otherwise one nonstationary tail index fixes the global contraction constants.
    have hnonstationaryTail : ∃ k, N ≤ k ∧ ∇ f (x k) ≠ 0 := by
      simpa using hstationaryTail
    rcases hnonstationaryTail with ⟨k0, hk0N, hk0grad⟩
    have hxk0 : x k0 ∈ Metric.ball xStar ε := hNball k0 hk0N
    have hdesc0 : IsDescentDirectionAt f (x k0) (d k0) := h_descent k0 hk0grad
    have hdk0_ne : d k0 ≠ 0 := hdesc0.direction_ne
    have hm_le_M : m ≤ M := by
      have hcompare :
          m * ‖d k0‖ ^ (2 : ℕ) ≤ M * ‖d k0‖ ^ (2 : ℕ) := by
        exact le_trans (h_hessianLower hxk0 (d k0)) (h_hessianUpper hxk0 (d k0))
      exact
        le_of_mul_le_mul_right
          (by simpa [mul_comm] using hcompare)
          (pow_pos (norm_pos_iff.mpr hdk0_ne) 2)
    have hMpos : 0 < M := lt_of_lt_of_le hm hm_le_M
    have hsin_pos : 0 < Real.sin μ :=
      sin_pos_of_angle_le_pi_div_two_sub (d k0) (-(∇ f (x k0))) hμ (h_angle k0 hk0grad)
    let γ : ℝ := 1 - (m * Real.sin μ / M) ^ (2 : ℕ)
    have hratio_nonneg : 0 ≤ m * Real.sin μ / M := by
      positivity
    have hratio_le_one : m * Real.sin μ / M ≤ 1 := by
      refine (div_le_iff₀ hMpos).2 ?_
      calc
        m * Real.sin μ ≤ m * 1 := by
          gcongr
          exact Real.sin_le_one μ
        _ = m := by ring
        _ ≤ 1 * M := by simpa using hm_le_M
    have hγ_nonneg : 0 ≤ γ := by
      dsimp [γ]
      nlinarith
    have hγ_lt_one : γ < 1 := by
      dsimp [γ]
      have hratio_pos : 0 < m * Real.sin μ / M := by positivity
      nlinarith
    let β : ℝ := (γ + 1) / 2
    have hβ0 : 0 < β := by
      dsimp [β]
      nlinarith [hγ_nonneg]
    have hβ1 : β < 1 := by
      dsimp [β]
      nlinarith [hγ_lt_one]
    let δ : ℝ := Real.sqrt β
    have hδ0 : 0 < δ := Real.sqrt_pos.mpr hβ0
    have hδ_nonneg : 0 ≤ δ := hδ0.le
    have hδ_sq : δ ^ (2 : ℕ) = β := by
      dsimp [δ]
      simpa [pow_two] using Real.sq_sqrt hβ0.le
    have hδ1 : δ < 1 := by
      have hδsq_lt : δ ^ (2 : ℕ) < 1 := by
        simpa [hδ_sq] using hβ1
      nlinarith
    have hγ_le_β : γ ≤ β := by
      dsimp [β]
      nlinarith
    have hgap_nonneg :
        ∀ k : ℕ, N ≤ k → 0 ≤ f (x k) - f xStar := by
      intro k hk
      have hxk : x k ∈ Metric.ball xStar ε := hNball k hk
      have hlower :
          (1 / 2 : ℝ) * m * ‖x k - xStar‖ ^ (2 : ℕ) ≤ f (x k) - f xStar :=
        ReasLib.Optimization.Optimality.value_sub_ge_of_hessian_lower_bound
          (f := f) (xStar := xStar) (ε := ε) h_localMin hC2 (x k) m
          (fun z hz y ↦ h_hessianLower hz y) hxk
      nlinarith [hlower, hm]
    have hgap_rec :
        ∀ k : ℕ, N ≤ k →
          f (x (k + 1)) - f xStar ≤ γ * (f (x k) - f xStar) := by
      intro k hk
      have hxk : x k ∈ Metric.ball xStar ε := hNball k hk
      have hxk1 : x (k + 1) ∈ Metric.ball xStar ε :=
        hNball (k + 1) (le_trans hk (Nat.le_succ _))
      have hdrop :
          ((Real.sin μ) ^ (2 : ℕ) / (2 * M)) * ‖∇ f (x k)‖ ^ (2 : ℕ) ≤
            f (x k) - f (x (k + 1)) :=
        decrease_ge_sin_sq_of_exact f x d α xStar ε m M μ h_descent h_exactLineSearch
          h_update h_hasGradientAt hμ h_angle hC2 hm h_hessianLower h_hessianUpper hxk hxk1
      have hupper :
          f (x k) - f xStar ≤ (1 / 2 : ℝ) * M * ‖x k - xStar‖ ^ (2 : ℕ) :=
        ReasLib.Optimization.Optimality.value_sub_le_of_hessian_upper_bound
          (f := f) (xStar := xStar) (ε := ε) h_localMin hC2 (x k) M
          (fun z hz y ↦ h_hessianUpper hz y) hxk
      have hgradLower :
          m * ‖x k - xStar‖ ≤ ‖∇ f (x k)‖ :=
        ReasLib.Optimization.Optimality.norm_gradient_ge_of_hessian_lower_bound
          (f := f) (xStar := xStar) (ε := ε) h_localMin hC2 (x k) m
          (fun z hz y ↦ h_hessianLower hz y) hxk
      have hgrad_sq :
          m ^ (2 : ℕ) * ‖x k - xStar‖ ^ (2 : ℕ) ≤ ‖∇ f (x k)‖ ^ (2 : ℕ) := by
        have hgrad_nonneg : 0 ≤ ‖∇ f (x k)‖ := norm_nonneg _
        have hmul_nonneg : 0 ≤ m * ‖x k - xStar‖ := by positivity
        nlinarith [hgradLower, hgrad_nonneg, hmul_nonneg]
      have hgap_to_grad :
          (2 * m ^ (2 : ℕ) / M) * (f (x k) - f xStar) ≤ ‖∇ f (x k)‖ ^ (2 : ℕ) := by
        have hgap_to_norm :
            (2 * m ^ (2 : ℕ) / M) * (f (x k) - f xStar) ≤
              m ^ (2 : ℕ) * ‖x k - xStar‖ ^ (2 : ℕ) := by
          have htwice_gap :
              2 * (f (x k) - f xStar) ≤ M * ‖x k - xStar‖ ^ (2 : ℕ) := by
            nlinarith [hupper]
          have hscale_nonneg : 0 ≤ m ^ (2 : ℕ) / M := by
            positivity
          have hscaled :
              (m ^ (2 : ℕ) / M) * (2 * (f (x k) - f xStar)) ≤
                (m ^ (2 : ℕ) / M) * (M * ‖x k - xStar‖ ^ (2 : ℕ)) := by
            exact mul_le_mul_of_nonneg_left htwice_gap hscale_nonneg
          calc
            (2 * m ^ (2 : ℕ) / M) * (f (x k) - f xStar)
                = (m ^ (2 : ℕ) / M) * (2 * (f (x k) - f xStar)) := by
                    field_simp [hMpos.ne']
            _ ≤ (m ^ (2 : ℕ) / M) * (M * ‖x k - xStar‖ ^ (2 : ℕ)) := hscaled
            _ = m ^ (2 : ℕ) * ‖x k - xStar‖ ^ (2 : ℕ) := by
                  field_simp [hMpos.ne']
        exact le_trans hgap_to_norm hgrad_sq
      have hdrop_gap :
          (m * Real.sin μ / M) ^ (2 : ℕ) * (f (x k) - f xStar) ≤
            f (x k) - f (x (k + 1)) := by
        have hpref_nonneg : 0 ≤ (Real.sin μ) ^ (2 : ℕ) / (2 * M) := by
          positivity
        have hscaled :
            ((Real.sin μ) ^ (2 : ℕ) / (2 * M)) *
                ((2 * m ^ (2 : ℕ) / M) * (f (x k) - f xStar)) ≤
              ((Real.sin μ) ^ (2 : ℕ) / (2 * M)) * ‖∇ f (x k)‖ ^ (2 : ℕ) := by
          exact mul_le_mul_of_nonneg_left hgap_to_grad hpref_nonneg
        calc
          (m * Real.sin μ / M) ^ (2 : ℕ) * (f (x k) - f xStar)
              =
            ((Real.sin μ) ^ (2 : ℕ) / (2 * M)) *
              ((2 * m ^ (2 : ℕ) / M) * (f (x k) - f xStar)) := by
                field_simp [hMpos.ne']
          _ ≤ ((Real.sin μ) ^ (2 : ℕ) / (2 * M)) * ‖∇ f (x k)‖ ^ (2 : ℕ) := hscaled
          _ ≤ f (x k) - f (x (k + 1)) := hdrop
      dsimp [γ]
      nlinarith [hdrop_gap]
    have hgap_tail :
        ∀ n : ℕ, f (x (N + n)) - f xStar ≤ (f (x N) - f xStar) * β ^ n := by
      intro n
      induction n with
      | zero =>
          simp
      | succ n ihn =>
          have hrec :
              f (x (N + n + 1)) - f xStar ≤ γ * (f (x (N + n)) - f xStar) := by
            simpa [Nat.add_assoc] using hgap_rec (N + n) (Nat.le_add_right N n)
          have hgap_nonneg_n :
              0 ≤ f (x (N + n)) - f xStar :=
            hgap_nonneg (N + n) (Nat.le_add_right N n)
          calc
            f (x (N + n + 1)) - f xStar ≤ γ * (f (x (N + n)) - f xStar) := hrec
            _ ≤ β * ((f (x N) - f xStar) * β ^ n) := by
                  gcongr
            _ = (f (x N) - f xStar) * β ^ (n + 1) := by
                  rw [pow_succ']
                  ring
    let K : ℝ := Real.sqrt ((2 / m) * (f (x N) - f xStar))
    have hK_nonneg : 0 ≤ K := by
      exact Real.sqrt_nonneg _
    have hK_sq_nonneg : 0 ≤ (2 / m) * (f (x N) - f xStar) := by
      have hgapN : 0 ≤ f (x N) - f xStar := hgap_nonneg N le_rfl
      positivity
    have hnorm_tail :
        ∀ n : ℕ, ‖x (N + n) - xStar‖ ≤ K * δ ^ n := by
      intro n
      have hxBall : x (N + n) ∈ Metric.ball xStar ε := hNball (N + n) (Nat.le_add_right N n)
      have hlower :
          (1 / 2 : ℝ) * m * ‖x (N + n) - xStar‖ ^ (2 : ℕ) ≤
            f (x (N + n)) - f xStar :=
        ReasLib.Optimization.Optimality.value_sub_ge_of_hessian_lower_bound
          (f := f) (xStar := xStar) (ε := ε) h_localMin hC2 (x (N + n)) m
          (fun z hz y ↦ h_hessianLower hz y) hxBall
      have hsq_bound :
          ‖x (N + n) - xStar‖ ^ (2 : ℕ) ≤
            ((2 / m) * (f (x N) - f xStar)) * β ^ n := by
        have hnorm_to_gap :
            ‖x (N + n) - xStar‖ ^ (2 : ℕ) ≤
              (2 / m) * (f (x (N + n)) - f xStar) := by
          have hscale_nonneg : 0 ≤ 2 / m := by positivity
          have hscaled :
              (2 / m) * ((1 / 2 : ℝ) * m * ‖x (N + n) - xStar‖ ^ (2 : ℕ)) ≤
                (2 / m) * (f (x (N + n)) - f xStar) := by
            exact mul_le_mul_of_nonneg_left hlower hscale_nonneg
          calc
            ‖x (N + n) - xStar‖ ^ (2 : ℕ)
                = (2 / m) * ((1 / 2 : ℝ) * m * ‖x (N + n) - xStar‖ ^ (2 : ℕ)) := by
                    field_simp [hm.ne']
            _ ≤ (2 / m) * (f (x (N + n)) - f xStar) := hscaled
        calc
          ‖x (N + n) - xStar‖ ^ (2 : ℕ) ≤ (2 / m) * (f (x (N + n)) - f xStar) := hnorm_to_gap
          _ ≤ (2 / m) * ((f (x N) - f xStar) * β ^ n) := by
                gcongr
                exact hgap_tail n
          _ = ((2 / m) * (f (x N) - f xStar)) * β ^ n := by
                ring
      have hK_sq :
          K ^ (2 : ℕ) = (2 / m) * (f (x N) - f xStar) := by
        dsimp [K]
        simpa [pow_two] using Real.sq_sqrt hK_sq_nonneg
      have hδn_sq : (δ ^ n) ^ (2 : ℕ) = β ^ n := by
        calc
          (δ ^ n) ^ (2 : ℕ) = δ ^ (n * 2) := by rw [pow_mul]
          _ = δ ^ (2 * n) := by simp [Nat.mul_comm]
          _ = (δ ^ (2 : ℕ)) ^ n := by rw [pow_mul]
          _ = β ^ n := by rw [hδ_sq]
      have hright_sq :
          (K * δ ^ n) ^ (2 : ℕ) =
            ((2 / m) * (f (x N) - f xStar)) * β ^ n := by
        have hK_mul : K * K = (2 / m) * (f (x N) - f xStar) := by
          simpa [pow_two] using hK_sq
        have hδn_mul : δ ^ n * δ ^ n = β ^ n := by
          simpa [pow_two] using hδn_sq
        calc
          (K * δ ^ n) ^ (2 : ℕ) = (K * K) * (δ ^ n * δ ^ n) := by
            ring
          _ = ((2 / m) * (f (x N) - f xStar)) * β ^ n := by
            rw [hK_mul, hδn_mul]
      have hright_nonneg : 0 ≤ K * δ ^ n := by
        exact mul_nonneg hK_nonneg (pow_nonneg hδ_nonneg _)
      have hsq :
          ‖x (N + n) - xStar‖ ^ (2 : ℕ) ≤ (K * δ ^ n) ^ (2 : ℕ) := by
        simpa [hright_sq] using hsq_bound
      have habs := (sq_le_sq).1 hsq
      simpa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hright_nonneg] using habs
    exact
      existsNonnegQLinearMajorant_of_tailGeometricBound x xStar (N := N) (K := K) (β := δ) hK_nonneg hδ0 hδ1 hnorm_tail

/-- Exact nonnegative-ray line-search iterates converging to a local minimizer converge
at least `R`-linearly if the search angles at nonstationary iterates are uniformly
bounded away from `π / 2` and the objective is locally `C²` with a positive lower and
finite upper Hessian quadratic-form bound. The first `R`-rate may be zero. -/
theorem rAtLeastLinearConvergenceTo_of_exact
    (f : Point → ℝ) (x d : ℕ → Point) (α : ℕ → ℝ) (xStar : Point) (ε m M μ : ℝ)
    (h_descent : ∀ k : ℕ, ∇ f (x k) ≠ 0 → IsDescentDirectionAt f (x k) (d k))
    (h_exactLineSearch : ∀ k : ℕ, IsExactLineSearchStepOnNonnegativeRay f (x k) (d k) (α k))
    (h_update : ∀ k : ℕ, x (k + 1) = x k + α k • d k)
    (h_hasGradientAt : ∀ k : ℕ, HasGradientAt f (∇ f (x k)) (x k))
    (h_tendsto : Tendsto x atTop (nhds xStar))
    (h_localMin : IsLocalMin f xStar)
    (hμ : 0 < μ)
    (h_angle :
      ∀ k : ℕ, ∇ f (x k) ≠ 0 →
        InnerProductGeometry.angle (d k) (-(∇ f (x k))) ≤ Real.pi / 2 - μ)
    (hε : 0 < ε)
    (hC2 : ContDiffOn ℝ 2 f (Metric.ball xStar ε))
    (hm : 0 < m)
    (h_hessianLower :
      ∀ ⦃z : Point⦄, z ∈ Metric.ball xStar ε → ∀ y : Point,
        m * ‖y‖ ^ (2 : ℕ) ≤ inner ℝ y ((fderiv ℝ (∇ f) z) y))
    (h_hessianUpper :
      ∀ ⦃z : Point⦄, z ∈ Metric.ball xStar ε → ∀ y : Point,
        inner ℝ y ((fderiv ℝ (∇ f) z) y) ≤ M * ‖y‖ ^ (2 : ℕ)) :
    rAtLeastLinearConvergenceTo x xStar :=
  (rAtLeastLinearConvergenceTo_iff_exists_nonneg_qLinearMajorant x xStar).2
    (exists_qLinearMajorant_of_exact f x d α xStar ε m M μ h_descent h_exactLineSearch
      h_update h_hasGradientAt h_tendsto h_localMin hμ h_angle hε hC2 hm h_hessianLower h_hessianUpper)

end LineSearch
