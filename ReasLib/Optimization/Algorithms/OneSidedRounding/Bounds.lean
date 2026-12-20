/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.OneSidedRounding
public import ReasLib.Analysis.Convex.Ellipsoid.Rounding
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import ReasLib.Analysis.Convex.Ellipsoid.Volume
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iteration bounds for one-sided ellipsoid rounding

The unit ellipsoid stays inside the convex set at each continuing step. In dimension
one, the shape determinant grows by exactly `(1 + σₖ)²`, where `σₖ` is the
step's rounding parameter. In positive dimension, a lower bound on that parameter
gives a uniform increase in the log determinant.

Starting from an `R`-rounding also bounds the terminal log determinant by ellipsoid
volume comparison. Combining the bounds gives an iteration limit proportional to
`n log R` for fixed target rounding factor `γ > 1`.
-/

public section

open Matrix
open scoped EllipsoidNotation PositiveDefMatrixNorm RealInnerProductSpace

namespace OneSidedRounding

variable {n : ℕ}

private lemma two_thirds_le_dim_ratio
    (hn : 2 ≤ n) :
    (2 / 3 : ℝ) ≤ (n : ℝ) / (n + 1 : ℝ) := by
  have hn_real : (2 : ℝ) ≤ n := by
    exact_mod_cast hn
  have hden_pos : 0 < (n : ℝ) + 1 := by
    positivity
  rw [le_div_iff₀ hden_pos]
  nlinarith

section

variable {gamma : ℝ}

/-- For `γ > 1`, the rational determinant gain at the dimension-one stopping boundary
`σ = (γ - 1) / 2` is strictly below the uniform gain coefficient. -/
lemma rational_gain_lt_uniform_gain_at_dim_one_boundary
    (hgamma : 1 < gamma) :
    2 * (((gamma - 1) / 2) ^ (2 : ℕ)) /
        ((1 + (gamma - 1) / 2) * (2 + (gamma - 1) / 2)) <
      4 * (gamma - 1) ^ (2 : ℕ) / ((1 + 2 * gamma) * (2 + gamma)) := by
  have hden_left_pos : 0 < ((1 + (gamma - 1) / 2) * (2 + (gamma - 1) / 2)) := by
    exact mul_pos (by linarith) (by linarith)
  have hden_right_pos : 0 < ((1 + 2 * gamma) * (2 + gamma)) := by
    exact mul_pos (by linarith) (by linarith)
  have hcross :
      2 * (((gamma - 1) / 2) ^ (2 : ℕ)) * ((1 + 2 * gamma) * (2 + gamma)) <
        4 * (gamma - 1) ^ (2 : ℕ) * ((1 + (gamma - 1) / 2) * (2 + (gamma - 1) / 2)) := by
    have ht : 0 < gamma - 1 := sub_pos.mpr hgamma
    have hgain : 0 < (gamma - 1) ^ 2 * ((7 : ℝ) / 2 + 3 * (gamma - 1) / 2) := by
      positivity
    nlinarith only [hgain]
  exact (div_lt_div_iff₀ hden_left_pos hden_right_pos).2 hcross

private lemma uniform_gamma_drop_le_dim_one_exact_gain
    (hgamma : 1 < gamma) {σ : ℝ}
    (hσ : (gamma - 1) / 2 ≤ σ) :
    4 * (gamma - 1) ^ (2 : ℕ) / ((1 + 2 * gamma) * (2 + gamma)) ≤
      2 * Real.log (1 + σ) := by
  let σ0 : ℝ := (gamma - 1) / 2
  have hσ0_nonneg : 0 ≤ σ0 := by
    dsimp [σ0]
    linarith
  have hσ0_pos : 0 < 1 + σ0 := by
    dsimp [σ0]
    linarith
  have hconst_le_boundary :
      4 * (gamma - 1) ^ (2 : ℕ) / ((1 + 2 * gamma) * (2 + gamma)) ≤
        4 * σ0 / (σ0 + 2) := by
    dsimp [σ0]
    have hden1 : 0 < (1 + 2 * gamma) * (2 + gamma) := by
      exact mul_pos (by linarith) (by linarith)
    have hden2 : 0 < (gamma - 1) / 2 + 2 := by
      nlinarith
    have hcross :
        4 * (gamma - 1) ^ (2 : ℕ) * ((gamma - 1) / 2 + 2) ≤
          (4 * ((gamma - 1) / 2)) * ((1 + 2 * gamma) * (2 + gamma)) := by
      have ht : 0 ≤ gamma - 1 := sub_nonneg.mpr hgamma.le
      have hgain :
          0 ≤ (gamma - 1) * (18 + 10 * (gamma - 1) + 2 * (gamma - 1) ^ 2) := by
        positivity
      nlinarith only [hgain]
    exact (div_le_div_iff₀ hden1 hden2).2 hcross
  have hboundary_log :
      4 * σ0 / (σ0 + 2) ≤ 2 * Real.log (1 + σ0) := by
    have hlog := Real.le_log_one_add_of_nonneg hσ0_nonneg
    have hscaled : 2 * (2 * σ0 / (σ0 + 2)) ≤ 2 * Real.log (1 + σ0) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    have hrewrite : 4 * σ0 / (σ0 + 2) = 2 * (2 * σ0 / (σ0 + 2)) := by ring
    rw [hrewrite]
    exact hscaled
  have hσ0_le : 1 + σ0 ≤ 1 + σ := by
    dsimp [σ0]
    simpa [add_comm] using add_le_add_left hσ 1
  have hlog_mono :
      2 * Real.log (1 + σ0) ≤ 2 * Real.log (1 + σ) := by
    have hmono : Real.log (1 + σ0) ≤ Real.log (1 + σ) :=
      Real.log_le_log hσ0_pos hσ0_le
    linarith
  exact le_trans hconst_le_boundary (le_trans hboundary_log hlog_mono)

end

namespace Run

variable {C : Set (EuclideanSpace ℝ (Fin n))} {gamma R : ℝ}
  {v0 : EuclideanSpace ℝ (Fin n)} {G0 : Matrix (Fin n) (Fin n) ℝ}

private lemma uniform_gamma_drop_le_oneSided_increment_of_two_le
    (algorithm : Run C gamma v0 G0)
    (hn : 2 ≤ n)
    {T k : ℕ}
    (hsigma :
      ∀ j : ℕ, j < T →
        ((n : ℝ) / (n + 1 : ℝ)) * (gamma - 1) ≤ algorithm.oneSidedRoundingSigma j)
    (hk : k < T) :
    4 * (gamma - 1) ^ (2 : ℕ) / ((1 + 2 * gamma) * (2 + gamma)) ≤
      (2 * (algorithm.oneSidedRoundingSigma k) ^ (2 : ℕ)) /
        ((1 + algorithm.oneSidedRoundingSigma k) *
          (2 + algorithm.oneSidedRoundingSigma k)) := by
  let σ := algorithm.oneSidedRoundingSigma k
  let b : ℝ := (2 / 3 : ℝ) * (gamma - 1)
  have hgamma : 1 < gamma := algorithm.gamma_one_lt
  have hgamma_sub_nonneg : 0 ≤ gamma - 1 := by
    linarith
  have hratio : (2 / 3 : ℝ) ≤ (n : ℝ) / (n + 1 : ℝ) :=
    two_thirds_le_dim_ratio hn
  have hσ_lower :
      b ≤ σ := by
    have hmul :
        (2 / 3 : ℝ) * (gamma - 1) ≤ ((n : ℝ) / (n + 1 : ℝ)) * (gamma - 1) := by
      gcongr
    exact le_trans hmul (hsigma k hk)
  have hb_nonneg : 0 ≤ b := by
    positivity
  have hσ_nonneg : 0 ≤ σ := by
    exact le_trans hb_nonneg hσ_lower
  have hb_den_pos : 0 < ((1 + b) * (2 + b)) := by
    positivity
  have hσ_den_pos : 0 < ((1 + σ) * (2 + σ)) := by
    positivity
  have htarget_eq :
      4 * (gamma - 1) ^ (2 : ℕ) / ((1 + 2 * gamma) * (2 + gamma)) =
        2 * b ^ (2 : ℕ) / ((1 + b) * (2 + b)) := by
    dsimp [b]
    have h₁ : 0 < 1 + 2 * gamma := by linarith
    have h₂ : 0 < 2 + gamma := by linarith
    have hb₁ : 0 < 1 + b := by positivity
    have hb₂ : 0 < 2 + b := by positivity
    dsimp [b] at hb₁ hb₂
    field_simp [h₁.ne', h₂.ne', hb₁.ne', hb₂.ne']
    ring
  have hmono_cross :
      b ^ (2 : ℕ) * ((1 + σ) * (2 + σ)) ≤
        σ ^ (2 : ℕ) * ((1 + b) * (2 + b)) := by
    have hfactor_nonneg : 0 ≤ 3 * b * σ + 2 * b + 2 * σ := by
      positivity
    have hprod := mul_nonneg (sub_nonneg.mpr hσ_lower) hfactor_nonneg
    nlinarith only [hprod]
  have hmono :
      2 * b ^ (2 : ℕ) / ((1 + b) * (2 + b)) ≤
        2 * σ ^ (2 : ℕ) / ((1 + σ) * (2 + σ)) := by
    apply (div_le_div_iff₀ hb_den_pos hσ_den_pos).2
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hmono_cross (by norm_num : (0 : ℝ) ≤ 2)
  rw [htarget_eq]
  simpa [σ] using hmono

/-- A lower bound `c` on every log determinant increment up to time `T` gives total
log determinant growth of at least `c T` from the initial shape. -/
lemma logdet_growth_lower_bound_upto
    (algorithm : Run C gamma v0 G0)
    {T : ℕ} {c : ℝ}
    (hstep :
      ∀ k : ℕ, k < T →
        c ≤ Real.log (Matrix.det (algorithm.shape (k + 1))) -
          Real.log (Matrix.det (algorithm.shape k))) :
    c * (T : ℝ) ≤
      Real.log (Matrix.det (algorithm.shape T)) - Real.log (Matrix.det G0) := by
  induction T with
  | zero =>
      simp [algorithm.shape_zero]
  | succ T ih =>
      have hstep_last :
          c ≤ Real.log (Matrix.det (algorithm.shape (T + 1))) -
            Real.log (Matrix.det (algorithm.shape T)) :=
        hstep T (Nat.lt_succ_self T)
      have hstep_prefix :
          ∀ k : ℕ, k < T →
            c ≤ Real.log (Matrix.det (algorithm.shape (k + 1))) -
              Real.log (Matrix.det (algorithm.shape k)) := by
        intro k hk
        exact hstep k (Nat.lt_trans hk (Nat.lt_succ_self T))
      have hprefix := ih hstep_prefix
      have hcast : c * ((T + 1 : ℕ) : ℝ) = c * (T : ℝ) + c := by
        norm_num [left_distrib, right_distrib]
      rw [hcast]
      have hshape :
          Real.log (Matrix.det (algorithm.shape (T + 1))) - Real.log (Matrix.det G0) =
            (Real.log (Matrix.det (algorithm.shape (T + 1))) -
              Real.log (Matrix.det (algorithm.shape T))) +
            (Real.log (Matrix.det (algorithm.shape T)) - Real.log (Matrix.det G0)) := by
        ring
      rw [hshape]
      linarith

/-- In positive dimension, if the terminal unit ellipsoid is contained in a set with
initial rounding radius `R`, the log determinant grows by at most `2 n log R`. -/
lemma terminal_logdet_upper_bound_of_rounding_containment
    (algorithm : Run C gamma v0 G0)
    (hn : 1 ≤ n)
    {T : ℕ}
    (hInitial : IsBetaRounding C R G0 v0)
    (hFinal : W[1]((algorithm.center T), (algorithm.shape T)) ⊆ C) :
    Real.log (Matrix.det (algorithm.shape T)) - Real.log (Matrix.det G0) ≤
      2 * (n : ℝ) * Real.log R := by
  exact log_det_sub_le_of_unit_matrixEllipsoid_subset
    (algorithm.shape_posDef T) algorithm.initial_shape_posDef hn
    (hFinal.trans hInitial.subset_beta_ellipsoid)

/-- In dimension one, the maximizer displacement has coordinate square `rₖ² det Gₖ`. -/
private lemma maximizer_coordinate_sq_eq_radius_sq_mul_det_of_dim_one
    (algorithm : Run C gamma v0 G0)
    (hn : n = 1) (k : ℕ) :
    ((algorithm.maximizer k - algorithm.center k).ofLp ⟨0, by omega⟩) ^ (2 : ℕ) =
      (algorithm.radius k) ^ (2 : ℕ) * Matrix.det (algorithm.shape k) := by
  subst n
  let d : EuclideanSpace ℝ (Fin 1) := algorithm.maximizer k - algorithm.center k
  have hdet_pos : 0 < Matrix.det (algorithm.shape k) :=
    (algorithm.shape_posDef k).det_pos
  have hquad_nonneg :
      0 ≤ inner ℝ d ((Matrix.toEuclideanLin (algorithm.shape k)⁻¹) d) := by
    have hPosLin : (Matrix.toEuclideanLin (algorithm.shape k)⁻¹).IsPositive :=
      Matrix.isPositive_toEuclideanLin_iff.mpr (algorithm.shape_posDef k).inv.posSemidef
    simpa [d, real_inner_comm] using hPosLin.inner_nonneg_right d
  have hr_sq :
      (algorithm.radius k) ^ (2 : ℕ) =
        inner ℝ d ((Matrix.toEuclideanLin (algorithm.shape k)⁻¹) d) := by
    rw [← maximizer_dualDistance_eq_radius (algorithm := algorithm) k,
      OneSidedRounding.dualDistance_eq_sqrt_inner_inv]
    exact Real.sq_sqrt hquad_nonneg
  have hlin :
      (((Matrix.toEuclideanLin (algorithm.shape k)⁻¹) d).ofLp 0) =
        (Matrix.det (algorithm.shape k))⁻¹ * d.ofLp 0 := by
    change (((algorithm.shape k)⁻¹ *ᵥ d.ofLp) 0) =
      (Matrix.det (algorithm.shape k))⁻¹ * d.ofLp 0
    rw [Matrix.inv_subsingleton, Matrix.det_fin_one]
    simp only [Ring.inverse_eq_inv, Matrix.mulVec_diagonal]
  have hinner :
      inner ℝ d ((Matrix.toEuclideanLin (algorithm.shape k)⁻¹) d) =
        ((d.ofLp 0) ^ (2 : ℕ)) / Matrix.det (algorithm.shape k) := by
    calc
      inner ℝ d ((Matrix.toEuclideanLin (algorithm.shape k)⁻¹) d) =
          dotProduct d.ofLp (((Matrix.toEuclideanLin (algorithm.shape k)⁻¹) d).ofLp) := by
            rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      _ = d.ofLp 0 * (((Matrix.toEuclideanLin (algorithm.shape k)⁻¹) d).ofLp 0) := by
            simp only [dotProduct, Fin.sum_univ_one]
      _ = d.ofLp 0 * ((Matrix.det (algorithm.shape k))⁻¹ * d.ofLp 0) := by
            rw [hlin]
      _ = ((d.ofLp 0) ^ (2 : ℕ)) / Matrix.det (algorithm.shape k) := by
            field_simp [hdet_pos.ne']
  have hcoord :
      (d.ofLp 0) ^ (2 : ℕ) = (algorithm.radius k) ^ (2 : ℕ) * Matrix.det (algorithm.shape k) := by
    rw [hr_sq, hinner]
    field_simp [hdet_pos.ne']
  simpa [d] using hcoord

/-- In dimension one, a continuing step multiplies the shape determinant by
`(1 + σₖ)^2`. -/
lemma det_shape_succ_eq_of_dim_one
    (algorithm : Run C gamma v0 G0)
    (hn : n = 1) {k : ℕ}
    (hk : ¬ algorithm.stoppingCriterion k) :
    Matrix.det (algorithm.shape (k + 1)) =
      (1 + algorithm.oneSidedRoundingSigma k) ^ (2 : ℕ) * Matrix.det (algorithm.shape k) := by
  subst n
  have hradius_lt : gamma < algorithm.radius k := by
    rw [OneSidedRounding.Run.stoppingCriterion, OneSidedRounding.shouldStop] at hk
    simpa using not_le.mp hk
  have hradius_ne_zero : algorithm.radius k ≠ 0 := by
    linarith [algorithm.gamma_one_lt, hradius_lt]
  have hradius_ne_one : algorithm.radius k - 1 ≠ 0 := by
    linarith [algorithm.gamma_one_lt, hradius_lt]
  have halpha :
      OneSidedRounding.alphaStar 1 (algorithm.radius k) = 1 := by
    unfold OneSidedRounding.alphaStar
    field_simp [hradius_ne_one]
    ring
  have hdet_step :
      Matrix.det (algorithm.shape (k + 1)) =
        OneSidedRounding.beta 1 (algorithm.radius k) *
          ((algorithm.maximizer k - algorithm.center k).ofLp 0) ^ (2 : ℕ) := by
    rw [algorithm.shape_succ_of_not_stopping hk, OneSidedRounding.nextShape, halpha]
    simp [Matrix.vecMulVec_apply, pow_two]
  have hcoord :
      ((algorithm.maximizer k - algorithm.center k).ofLp 0) ^ (2 : ℕ) =
        (algorithm.radius k) ^ (2 : ℕ) * Matrix.det (algorithm.shape k) :=
    maximizer_coordinate_sq_eq_radius_sq_mul_det_of_dim_one algorithm rfl k
  have hsigma :
      algorithm.oneSidedRoundingSigma k = (algorithm.radius k - 1) / 2 :=
    sigma_eq_half_radius_sub_one_of_dim_one algorithm rfl k
  have hbeta :
      OneSidedRounding.beta 1 (algorithm.radius k) * (algorithm.radius k) ^ (2 : ℕ) =
        (1 + algorithm.oneSidedRoundingSigma k) ^ (2 : ℕ) := by
    rw [hsigma]
    unfold OneSidedRounding.beta OneSidedRounding.alphaStar
    field_simp [hradius_ne_zero, hradius_ne_one]
    ring
  calc
    Matrix.det (algorithm.shape (k + 1)) =
        OneSidedRounding.beta 1 (algorithm.radius k) *
          ((algorithm.maximizer k - algorithm.center k).ofLp 0) ^ (2 : ℕ) := hdet_step
    _ =
        OneSidedRounding.beta 1 (algorithm.radius k) *
          ((algorithm.radius k) ^ (2 : ℕ) * Matrix.det (algorithm.shape k)) := by
            rw [hcoord]
    _ =
        (OneSidedRounding.beta 1 (algorithm.radius k) * (algorithm.radius k) ^ (2 : ℕ)) *
          Matrix.det (algorithm.shape k) := by ring
    _ = (1 + algorithm.oneSidedRoundingSigma k) ^ (2 : ℕ) * Matrix.det (algorithm.shape k) := by
          rw [hbeta]

/-- In dimension one, a continuing step increases the log determinant by `2 log (1 + σₖ)`. -/
lemma logdet_increment_eq_of_dim_one
    (algorithm : Run C gamma v0 G0)
    (hn : n = 1) {k : ℕ}
    (hk : ¬ algorithm.stoppingCriterion k) :
    Real.log (Matrix.det (algorithm.shape (k + 1))) -
      Real.log (Matrix.det (algorithm.shape k)) =
        2 * Real.log (1 + algorithm.oneSidedRoundingSigma k) := by
  have hdet_step :=
    det_shape_succ_eq_of_dim_one algorithm hn hk
  have hsigma :
      algorithm.oneSidedRoundingSigma k = (algorithm.radius k - 1) / 2 :=
    sigma_eq_half_radius_sub_one_of_dim_one algorithm hn k
  have hn_real : (n : ℝ) = 1 := by
    exact_mod_cast hn
  have hradius_lt : gamma < algorithm.radius k := by
    rw [OneSidedRounding.Run.stoppingCriterion, OneSidedRounding.shouldStop,
      hn_real] at hk
    simpa using not_le.mp hk
  have hone_sigma_pos : 0 < 1 + algorithm.oneSidedRoundingSigma k := by
    rw [hsigma]
    linarith [algorithm.gamma_one_lt, hradius_lt]
  have hdetk_pos : 0 < Matrix.det (algorithm.shape k) :=
    (algorithm.shape_posDef k).det_pos
  calc
    Real.log (Matrix.det (algorithm.shape (k + 1))) -
        Real.log (Matrix.det (algorithm.shape k)) =
      Real.log ((1 + algorithm.oneSidedRoundingSigma k) ^ (2 : ℕ) *
          Matrix.det (algorithm.shape k)) -
        Real.log (Matrix.det (algorithm.shape k)) := by
          rw [hdet_step]
    _ = Real.log
          (((1 + algorithm.oneSidedRoundingSigma k) ^ (2 : ℕ) * Matrix.det (algorithm.shape k)) /
            Matrix.det (algorithm.shape k)) := by
          simpa using
            (Real.log_div (mul_ne_zero (pow_ne_zero 2 hone_sigma_pos.ne') hdetk_pos.ne')
              hdetk_pos.ne').symm
    _ = Real.log ((1 + algorithm.oneSidedRoundingSigma k) ^ (2 : ℕ)) := by
          have hcancel :
              ((1 + algorithm.oneSidedRoundingSigma k) ^ (2 : ℕ) *
                  Matrix.det (algorithm.shape k)) /
                Matrix.det (algorithm.shape k) =
                (1 + algorithm.oneSidedRoundingSigma k) ^ (2 : ℕ) := by
            field_simp [hdetk_pos.ne']
          rw [hcancel]
    _ = 2 * Real.log (1 + algorithm.oneSidedRoundingSigma k) := by
          simp [Real.log_pow]

private lemma mem_unit_ellipsoid_iff_coordinate_sq_le
    {G : Matrix (Fin 1) (Fin 1) ℝ} (hG : G.PosDef)
    {v y : EuclideanSpace ℝ (Fin 1)} :
    y ∈ W[1](v, G) ↔ ((y - v).ofLp 0) ^ 2 ≤ G.det := by
  set d := y - v
  have hlin : ((Matrix.toEuclideanLin G⁻¹) d).ofLp 0 = G.det⁻¹ * d.ofLp 0 := by
    change (G⁻¹ *ᵥ d.ofLp) 0 = _
    rw [Matrix.inv_subsingleton, Matrix.det_fin_one]
    simp only [Ring.inverse_eq_inv, Matrix.mulVec_diagonal]
  have hquad : inner ℝ ((Matrix.toEuclideanLin G⁻¹) d) d = (d.ofLp 0) ^ 2 / G.det := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [dotProduct, Fin.sum_univ_one, hlin, div_eq_mul_inv]
    ring
  rw [mem_matrixEllipsoid_iff, hquad, Real.sqrt_le_iff]
  simp only [zero_le_one, true_and, one_pow]
  simpa using (div_le_iff₀ hG.det_pos : (d.ofLp 0) ^ 2 / G.det ≤ 1 ↔ _)

private lemma unitEllipsoid_succ_subset_of_dim_one
    (algorithm : Run C gamma v0 G0) (hn : n = 1) {k : ℕ}
    (hk : ¬ algorithm.stoppingCriterion k)
    (hprev : W[1]((algorithm.center k), (algorithm.shape k)) ⊆ C) :
    W[1]((algorithm.center (k + 1)), (algorithm.shape (k + 1))) ⊆ C := by
  subst n
  let v := algorithm.center k
  let g := algorithm.maximizer k - v
  let r := algorithm.radius k
  let a : ℝ := (r - 1) / (2 * r)
  let b : ℝ := (r + 1) / (2 * r)
  have hgamma : gamma < r := by
    simpa [r, OneSidedRounding.Run.stoppingCriterion, OneSidedRounding.shouldStop] using not_le.mp
      (show ¬ r ≤ gamma * (↑(1 : ℕ) : ℝ) from hk)
  have hr : 1 < r := algorithm.gamma_one_lt.trans hgamma
  have hrpos : 0 < r := by linarith
  have hb : 0 < b := by
    dsimp [b]
    positivity
  have halpha : OneSidedRounding.alphaStar 1 r = 1 := by
    unfold OneSidedRounding.alphaStar
    field_simp [show r - 1 ≠ 0 by linarith]
    ring
  have hcenter : algorithm.center (k + 1) = v + a • g := by
    rw [algorithm.center_succ_of_not_stopping hk, OneSidedRounding.nextCenter, halpha, one_mul]
  have hcoord : (g.ofLp 0) ^ 2 = r ^ 2 * (algorithm.shape k).det :=
    maximizer_coordinate_sq_eq_radius_sq_mul_det_of_dim_one algorithm rfl k
  have hg : g.ofLp 0 ≠ 0 := by
    have hpos := mul_pos (pow_pos hrpos 2) (algorithm.shape_posDef k).det_pos
    intro hz
    exact hpos.ne' (by simpa [hz] using hcoord.symm)
  have hdet : (algorithm.shape (k + 1)).det = b ^ 2 * (g.ofLp 0) ^ 2 := by
    rw [det_shape_succ_eq_of_dim_one algorithm rfl hk,
      sigma_eq_half_radius_sub_one_of_dim_one algorithm rfl, hcoord]
    change (1 + (r - 1) / 2) ^ 2 * (algorithm.shape k).det =
      b ^ 2 * (r ^ 2 * (algorithm.shape k).det)
    dsimp [b]
    field_simp [hrpos.ne']
    ring
  let l : ℝ := -1 / r
  let x := v + l • g
  have hx : x ∈ C := by
    apply hprev
    apply (mem_unit_ellipsoid_iff_coordinate_sq_le (algorithm.shape_posDef k)).2
    change ((v + l • g - v).ofLp 0) ^ 2 ≤ _
    rw [add_sub_cancel_left]
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, hcoord]
    dsimp [l]
    apply le_of_eq
    field_simp [hrpos.ne']
  intro y hy
  have hsq := (mem_unit_ellipsoid_iff_coordinate_sq_le (algorithm.shape_posDef (k + 1))).1 hy
  rw [hcenter, hdet] at hsq
  let t := (y - v).ofLp 0 / g.ofLp 0
  have htcoord : t * g.ofLp 0 = (y - v).ofLp 0 := div_mul_cancel₀ _ hg
  have hycoord : (y - (v + a • g)).ofLp 0 = (t - a) * g.ofLp 0 := by
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at htcoord ⊢
    rw [sub_mul, htcoord]
    ring
  rw [hycoord, mul_pow] at hsq
  have hsq' := le_of_mul_le_mul_right hsq (sq_pos_of_ne_zero hg)
  obtain ⟨htlo, hthi⟩ := abs_le_of_sq_le_sq' hsq' hb.le
  have hab : a + b = 1 := by
    dsimp [a, b]
    field_simp [hrpos.ne']
    ring
  have hal : a - b = l := by
    dsimp [a, b, l]
    field_simp [hrpos.ne']
    ring
  have hlt : l ≤ t := by linarith
  have htu : t ≤ 1 := by linarith
  have hl : l < 1 :=
    (div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hrpos).trans zero_lt_one
  let w := (t - l) / (1 - l)
  have hw0 : 0 ≤ w := div_nonneg (sub_nonneg.mpr hlt) (sub_pos.mpr hl).le
  have hw1 : w ≤ 1 := (div_le_iff₀ (sub_pos.mpr hl)).2 (by linarith)
  have hwt : (1 - w) * l + w = t := by
    have heq : w * (1 - l) = t - l := div_mul_cancel₀ _ (sub_pos.mpr hl).ne'
    linarith
  have hy_eq : (1 - w) • x + w • algorithm.maximizer k = y := by
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    have hmax : algorithm.maximizer k = v + g := by
      dsimp [g, v]
      abel
    rw [hmax]
    change ((1 - w) • (v + l • g) + w • (v + g)).ofLp 0 = y.ofLp 0
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at htcoord ⊢
    calc
      (1 - w) * (v.ofLp 0 + l * g.ofLp 0) + w * (v.ofLp 0 + g.ofLp 0) =
          v.ofLp 0 + ((1 - w) * l + w) * g.ofLp 0 := by ring
      _ = y.ofLp 0 := by rw [hwt, htcoord]; ring
  rw [← hy_eq]
  exact algorithm.convexSet hx (algorithm.maximizer_mem_and_isMaxOn k).1
    (sub_nonneg.mpr hw1) hw0 (sub_add_cancel 1 w)

/-- At a continuing step, containment of the current unit ellipsoid in the convex set
implies containment of the next unit ellipsoid. -/
theorem unitEllipsoid_subset_succ
    (algorithm : Run C gamma v0 G0) {k : ℕ}
    (hk_continue : ¬ algorithm.stoppingCriterion k)
    (hprev : W[1]((algorithm.center k), (algorithm.shape k)) ⊆ C) :
    W[1]((algorithm.center (k + 1)), (algorithm.shape (k + 1))) ⊆ C := by
  by_cases hn_two : 2 ≤ n
  · intro y hy
    set G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef} := algorithm.currentShape k
    set g : EuclideanSpace ℝ (Fin n) := algorithm.maximizer k - algorithm.center k
    set r : ℝ := Seminorm.dualNorm (positiveDefMatrixNorm G.1 G.2) g
    set α : ℝ := oneSidedRoundingAlphaStar G g
    set shift : EuclideanSpace ℝ (Fin n) :=
      (((algorithm.radius k - 1) / (2 * algorithm.radius k)) * α) • g
    have hradius :
        algorithm.radius k = r := by
      symm
      simpa [r, g, G, OneSidedRounding.dualDistance] using
        maximizer_dualDistance_eq_radius (algorithm := algorithm) k
    have hr :
        (n : ℝ) ≤ r := by
      have hstop_lt :
          gamma * (n : ℝ) < algorithm.radius k := by
        exact lt_of_not_ge hk_continue
      have hgamma_mul :
          (n : ℝ) ≤ gamma * (n : ℝ) := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right algorithm.gamma_one_lt.le (Nat.cast_nonneg n)
      rw [← hradius]
      exact le_trans hgamma_mul hstop_lt.le
    have hr0 : r ≠ 0 := by
      have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn_two
      linarith [le_trans hn_real hr]
    have hα : α ∈ Set.Ico (0 : ℝ) 1 :=
      oneSidedRoundingAlphaStar_mem_Ico G g hn_two hr
    have hy_shifted :
        y - algorithm.center k ∈
          W[1](shift, (oneSidedRoundingUpdatedMatrix G g α)) := by
      rw [center_succ_eq_oneSidedShift_of_not_stopping (algorithm := algorithm) hk_continue,
        shape_succ_eq_updatedMatrix_of_not_stopping (algorithm := algorithm)
          hk_continue] at hy
      change y ∈ W[1]((algorithm.center k + shift),
        (oneSidedRoundingUpdatedMatrix G g α)) at hy
      rw [mem_matrixEllipsoid_iff] at hy ⊢
      have hdisplacement : y - algorithm.center k - shift =
          y - (algorithm.center k + shift) := by abel
      rwa [hdisplacement]
    have hy_hull :
        y - algorithm.center k ∈
          convexHull ℝ (W[1](G.1) ∪ ({g} : Set (EuclideanSpace ℝ (Fin n)))) := by
      apply oneSidedRoundingEllipsoid_subset_convexHullOfWeightedUnitBallAndPoint G g hr0 hα
      change y - algorithm.center k ∈ W[1](((((r - 1) / (2 * r)) * α) • g),
        (oneSidedRoundingUpdatedMatrix G g α))
      rw [← hradius]
      exact hy_shifted
    have hpreimage_convex :
        Convex ℝ {z : EuclideanSpace ℝ (Fin n) | algorithm.center k + z ∈ C} :=
      algorithm.convexSet.affine_preimage
        ((AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin n)) (algorithm.center k)).toAffineMap)
    have hy_preimage :
        y - algorithm.center k ∈ {z : EuclideanSpace ℝ (Fin n) |
          algorithm.center k + z ∈ C} := by
      refine (convexHull_min ?_ hpreimage_convex) hy_hull
      intro z hz
      change algorithm.center k + z ∈ C
      rcases hz with hz | hz
      · apply hprev
        change z ∈ W[1]((algorithm.shape k)) at hz
        rw [mem_matrixEllipsoid_iff]
        rw [mem_centeredMatrixEllipsoid_iff] at hz
        simpa only [add_sub_cancel_left] using hz
      · rw [Set.mem_singleton_iff] at hz
        rw [hz]
        have htranslate : algorithm.center k + g = algorithm.maximizer k := by
          dsimp [g]
          abel
        rw [htranslate]
        exact (algorithm.maximizer_mem_and_isMaxOn k).1
    change algorithm.center k + (y - algorithm.center k) ∈ C at hy_preimage
    have htranslate : algorithm.center k + (y - algorithm.center k) = y := by abel
    simpa only [htranslate] using hy_preimage
  · by_cases hn_one : n = 1
    · exact unitEllipsoid_succ_subset_of_dim_one algorithm hn_one hk_continue hprev
    · have hn_zero : n = 0 := by omega
      subst n
      intro y _
      have hy_eq : y = algorithm.maximizer k := by
        ext i
        exact Fin.elim0 i
      rw [hy_eq]
      exact (algorithm.maximizer_mem_and_isMaxOn k).1

/-- Starting from an `R`-rounding, the unit ellipsoid remains contained in the set
at every iterate through a prefix of continuing steps. -/
lemma unitEllipsoid_subset_upto
    (algorithm : Run C gamma v0 G0)
    {T : ℕ}
    (hInitial : IsBetaRounding C R G0 v0)
    (hContinueStrict :
      ∀ k : ℕ, k < T →
        ¬ algorithm.stoppingCriterion k) :
    ∀ k : ℕ, k ≤ T → W[1]((algorithm.center k), (algorithm.shape k)) ⊆ C := by
  intro k hk
  induction k with
  | zero =>
      simpa [algorithm.center_zero, algorithm.shape_zero] using hInitial.unit_matrixEllipsoid_subset
  | succ k ih =>
      exact algorithm.unitEllipsoid_subset_succ (hContinueStrict k hk) (ih (Nat.le_of_succ_le hk))

/-- In dimension `n ≥ 1`, a one-sided run starting from an `R`-rounding and continuing for
`T` steps with `σₖ ≥ (n / (n + 1)) (γ - 1)` before falling below that threshold satisfies
`T ≤ ((1 + 2γ) (2 + γ) / (2 (γ - 1)²)) n log R`. -/
theorem iterations_le
    (algorithm : Run C gamma v0 G0)
    (hn : 1 ≤ n)
    {T : ℕ}
    (hInitial : IsBetaRounding C R G0 v0)
    (hContinueStrict :
      ∀ k : ℕ, k < T →
        ¬ algorithm.stoppingCriterion k)
    (hContinue :
      ∀ k : ℕ, k < T →
        ((n : ℝ) / (n + 1 : ℝ)) * (gamma - 1) ≤ algorithm.oneSidedRoundingSigma k)
    (_hStop :
      algorithm.oneSidedRoundingSigma T <
        ((n : ℝ) / (n + 1 : ℝ)) * (gamma - 1)) :
    (T : ℝ) ≤
      ((1 + 2 * gamma) * (2 + gamma)) / (2 * (gamma - 1) ^ (2 : ℕ)) *
        (n : ℝ) * Real.log R := by
  let c : ℝ :=
    4 * (gamma - 1) ^ (2 : ℕ) / ((1 + 2 * gamma) * (2 + gamma))
  have hfinal :
      W[1]((algorithm.center T), (algorithm.shape T)) ⊆ C :=
    unitEllipsoid_subset_upto (algorithm := algorithm) hInitial hContinueStrict T le_rfl
  have hupper :=
    terminal_logdet_upper_bound_of_rounding_containment algorithm hn hInitial hfinal
  have huniform :
      ∀ k : ℕ, k < T →
        c ≤ Real.log (Matrix.det (algorithm.shape (k + 1))) -
          Real.log (Matrix.det (algorithm.shape k)) := by
    intro k hk
    by_cases hdim1 : n = 1
    · have hsigma_half :
          (gamma - 1) / 2 ≤ algorithm.oneSidedRoundingSigma k := by
        have hratio :
            ((n : ℝ) / (n + 1 : ℝ)) * (gamma - 1) = (gamma - 1) / 2 := by
          have hdim1_real : (n : ℝ) = 1 := by
            exact_mod_cast hdim1
          rw [hdim1_real]
          ring
        simpa only [hratio] using hContinue k hk
      have hstep :
          Real.log (Matrix.det (algorithm.shape (k + 1))) -
            Real.log (Matrix.det (algorithm.shape k)) =
              2 * Real.log (1 + algorithm.oneSidedRoundingSigma k) :=
        logdet_increment_eq_of_dim_one algorithm hdim1
          (hContinueStrict k hk)
      rw [hstep]
      exact uniform_gamma_drop_le_dim_one_exact_gain (gamma := gamma) algorithm.gamma_one_lt
        hsigma_half
    · have hn_two : 2 ≤ n := by
        omega
      have huniform_rational :=
        uniform_gamma_drop_le_oneSided_increment_of_two_le algorithm hn_two
          (T := T) hContinue hk
      set G : {A : Matrix (Fin n) (Fin n) ℝ // A.PosDef} := algorithm.currentShape k
      set g : EuclideanSpace ℝ (Fin n) := algorithm.maximizer k - algorithm.center k
      set r : ℝ := Seminorm.dualNorm (positiveDefMatrixNorm G.1 G.2) g
      have hratio_nonneg :
          0 ≤ ((n : ℝ) / (n + 1 : ℝ)) * (gamma - 1) := by
        have hgamma_nonneg : 0 ≤ gamma - 1 := by
          linarith [algorithm.gamma_one_lt]
        exact mul_nonneg (div_nonneg (by positivity) (by positivity)) hgamma_nonneg
      have hsigma_nonneg : 0 ≤ algorithm.oneSidedRoundingSigma k := by
        exact le_trans hratio_nonneg (hContinue k hk)
      have hradius : r = algorithm.radius k := algorithm.maximizer_dualDistance_eq_radius k
      have hr : (n : ℝ) ≤ r := by
        rw [algorithm.sigma_eq_radius, ← hradius] at hsigma_nonneg
        have hden : 0 < (n : ℝ) + 1 := by positivity
        have hnum := (le_div_iff₀ hden).mp hsigma_nonneg
        exact sub_nonneg.mp (by simpa only [zero_mul] using hnum)
      have hα :
          oneSidedRoundingAlphaStar G g ∈ Set.Ico (0 : ℝ) 1 :=
        oneSidedRoundingAlphaStar_mem_Ico G g hn_two hr
      have hr0 : r ≠ 0 := by
        have hn_real : (2 : ℝ) ≤ n := by
          exact_mod_cast hn_two
        have htwo : (2 : ℝ) ≤ r := le_trans hn_real hr
        linarith
      have hpotential_lower :
          2 * (algorithm.oneSidedRoundingSigma k) ^ (2 : ℕ) /
              ((1 + algorithm.oneSidedRoundingSigma k) *
                (2 + algorithm.oneSidedRoundingSigma k)) ≤
            oneSidedRoundingPotential G g (oneSidedRoundingAlphaStar G g) := by
        exact oneSidedRoundingPotential_alphaStar_lower_bound_rational G g hn_two hr
      have hshape :
          algorithm.shape (k + 1) =
            oneSidedRoundingUpdatedMatrix G g (oneSidedRoundingAlphaStar G g) :=
        shape_succ_eq_updatedMatrix_of_not_stopping (algorithm := algorithm)
          (k := k) (hContinueStrict k hk)
      have hpotential_eq :
          oneSidedRoundingPotential G g (oneSidedRoundingAlphaStar G g) =
            Real.log (Matrix.det (algorithm.shape (k + 1)) / Matrix.det (algorithm.shape k)) := by
        calc
          oneSidedRoundingPotential G g (oneSidedRoundingAlphaStar G g) =
              Real.log
                (Matrix.det
                    (oneSidedRoundingUpdatedMatrix G g (oneSidedRoundingAlphaStar G g)) /
                  Matrix.det G.1) := by
                    simpa [r] using
                      oneSidedRoundingPotential_eq_log_det_ratio G g (by simpa [r] using hr0) hα
          _ =
              Real.log
                (Matrix.det (algorithm.shape (k + 1)) / Matrix.det (algorithm.shape k)) := by
                  simp only [hshape, G, OneSidedRounding.Run.currentShape]
      have hlog_div :
          Real.log (Matrix.det (algorithm.shape (k + 1)) / Matrix.det (algorithm.shape k)) =
            Real.log (Matrix.det (algorithm.shape (k + 1))) -
              Real.log (Matrix.det (algorithm.shape k)) := by
        rw [Real.log_div ((algorithm.shape_posDef (k + 1)).det_pos.ne')
          ((algorithm.shape_posDef k).det_pos.ne')]
      calc
        c ≤
            (2 * (algorithm.oneSidedRoundingSigma k) ^ (2 : ℕ)) /
              ((1 + algorithm.oneSidedRoundingSigma k) *
                (2 + algorithm.oneSidedRoundingSigma k)) := huniform_rational
        _ ≤ oneSidedRoundingPotential G g (oneSidedRoundingAlphaStar G g) := hpotential_lower
        _ =
            Real.log (Matrix.det (algorithm.shape (k + 1)) / Matrix.det (algorithm.shape k)) :=
              hpotential_eq
        _ =
            Real.log (Matrix.det (algorithm.shape (k + 1))) -
              Real.log (Matrix.det (algorithm.shape k)) := hlog_div
  have hlower := logdet_growth_lower_bound_upto algorithm huniform
  have hc_pos : 0 < c := by
    dsimp [c]
    have hden_pos : 0 < (1 + 2 * gamma) * (2 + gamma) := by
      exact mul_pos (by linarith [algorithm.gamma_one_lt]) (by linarith [algorithm.gamma_one_lt])
    exact div_pos (by
      have hgamma_sub_pos : 0 < gamma - 1 := by
        linarith [algorithm.gamma_one_lt]
      positivity) hden_pos
  have hbudget : c * (T : ℝ) ≤ 2 * (n : ℝ) * Real.log R := by
    linarith
  have hdiv :
      (T : ℝ) ≤ (2 * (n : ℝ) * Real.log R) / c := by
    exact (le_div_iff₀ hc_pos).2 (by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hbudget)
  have hcoeff :
      (2 * (n : ℝ) * Real.log R) / c =
        ((1 + 2 * gamma) * (2 + gamma)) / (2 * (gamma - 1) ^ (2 : ℕ)) *
          (n : ℝ) * Real.log R := by
    dsimp [c]
    have hgamma_sub_ne : gamma - 1 ≠ 0 := by
      linarith [algorithm.gamma_one_lt]
    have hden_ne : (1 + 2 * gamma) * (2 + gamma) ≠ 0 := by
      exact mul_ne_zero (by linarith [algorithm.gamma_one_lt]) (by linarith [algorithm.gamma_one_lt])
    field_simp [hgamma_sub_ne, hden_ne]
    ring
  rw [hcoeff] at hdiv
  exact hdiv

end Run

end OneSidedRounding
