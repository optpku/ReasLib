/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.ODE.Flow.HigherRegularity.Variational.LinearMapSmoothness
import ReasLib.Geometry.DifferentialGeometry.Analysis.ODE.Flow.LinearODE.Parametric
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

noncomputable section

namespace DifferentialGeometry.Analysis.ODE.Flow

open Set Metric Function
open scoped ContDiff NNReal

theorem contDiffOn_top_of_forall_nat
    {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {S : Set E}
    (h : ∀ k : ℕ, ContDiffOn 𝕜 (k : ℕ∞) f S) :
    ContDiffOn 𝕜 (∞ : WithTop ℕ∞) f S :=
  contDiffOn_infty.mpr h

section HartmanTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {r : ℝ≥0} {tmin tmax : ℝ} {Φ : E × ℝ → E}

@[deprecated_arg hM _hM (since := "2026-12-15"),
  deprecated_arg hMT_mid _hMT_mid (since := "2026-12-15"),
  deprecated_arg hr' _hr' (since := "2026-12-15"),
  deprecated_arg hρρ' _hρρ' (since := "2026-12-15"),
  deprecated_arg hA_bd _hA_bd (since := "2026-12-15")]
theorem IsLocalFlow.contDiffOn_top_local
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    {Ω : Set (ℝ × E)}
    (hΩ : IsOpen Ω)
    (hf_top : ContDiffOn ℝ ∞ (uncurry f) Ω)
    (hΩ_flow :
      ∀ x ∈ closedBall x₀ (r : ℝ), ∀ τ ∈ Icc tmin tmax,
        (τ, Φ (x, τ)) ∈ Ω)
    {T_out T_mid T M : ℝ} (hT : 0 < T) (hT_lt_mid : T < T_mid)
      (hT_mid_lt_out : T_mid < T_out) (_hM : 0 ≤ M)
      (_hMT_mid : M * T_mid < 1)
      (hsub : Icc (t₀ - T_out) (t₀ + T_out) ⊆ Icc tmin tmax)
    {ρ_out ρ_mid ρ : ℝ≥0} {r' : ℝ≥0} (_hr' : 0 < r')
      (hρ_lt_mid : (ρ : ℝ) < (ρ_mid : ℝ))
      (hρ_mid_lt_out : (ρ_mid : ℝ) < (ρ_out : ℝ))
      (_hρρ' : (ρ_mid : ℝ) + (r' : ℝ) ≤ (r : ℝ))
      (hρ_out_le_r : (ρ_out : ℝ) ≤ (r : ℝ))
    (_hA_bd : ∀ x ∈ closedBall x₀ (ρ_out : ℝ),
       ∀ τ ∈ Icc (t₀ - T_out) (t₀ + T_out),
       ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M) :
    ContDiffOn ℝ ∞ Φ (ball x₀ ρ ×ˢ Ioo (t₀ - T) (t₀ + T)) := by
  have hr : ball x₀ (ρ : ℝ) ⊆ closedBall x₀ (r : ℝ) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall
      ((hρ_lt_mid.trans hρ_mid_lt_out).le.trans hρ_out_le_r))
  have hi : Ioo (t₀ - T) (t₀ + T) ⊆ Icc tmin tmax :=
    Ioo_subset_Icc_self.trans ((Icc_subset_Icc (by linarith) (by linarith)).trans hsub)
  exact hΦ.contDiffOn_infty_of_mapsTo isOpen_ball hr
    (show t₀ ∈ Ioo (t₀ - T) (t₀ + T) from ⟨by linarith, by linarith⟩)
    hi hΩ hf_top (fun p hp => hΩ_flow p.1 (hr hp.1) p.2 (hi hp.2))

theorem IsLocalFlow.contDiffOn_top
    (hΦ : IsLocalFlow f t₀ x₀ r tmin tmax Φ)
    (hf_top : ContDiff ℝ ∞ (uncurry f))
    {T_out T_mid T M : ℝ} (hT : 0 < T) (hT_lt_mid : T < T_mid)
      (hT_mid_lt_out : T_mid < T_out) (hM : 0 ≤ M)
      (hMT_mid : M * T_mid < 1)
      (hsub : Icc (t₀ - T_out) (t₀ + T_out) ⊆ Icc tmin tmax)
    {ρ_out ρ_mid ρ : ℝ≥0} {r' : ℝ≥0} (hr' : 0 < r')
      (hρ_lt_mid : (ρ : ℝ) < (ρ_mid : ℝ))
      (hρ_mid_lt_out : (ρ_mid : ℝ) < (ρ_out : ℝ))
      (hρρ' : (ρ_mid : ℝ) + (r' : ℝ) ≤ (r : ℝ))
      (hρ_out_le_r : (ρ_out : ℝ) ≤ (r : ℝ))
    (hA_bd : ∀ x ∈ closedBall x₀ (ρ_out : ℝ),
       ∀ τ ∈ Icc (t₀ - T_out) (t₀ + T_out),
       ‖fderiv ℝ (f τ) (Φ ⟨x, τ⟩)‖ ≤ M) :
    ContDiffOn ℝ ∞ Φ
      ((ball x₀ (ρ : ℝ)) ×ˢ Ioo (t₀ - T) (t₀ + T)) := by
  exact hΦ.contDiffOn_top_local isOpen_univ hf_top.contDiffOn (fun _ _ _ _ => mem_univ _)
    hT hT_lt_mid hT_mid_lt_out hM hMT_mid hsub hr' hρ_lt_mid hρ_mid_lt_out hρρ' hρ_out_le_r hA_bd

end HartmanTheorem

end DifferentialGeometry.Analysis.ODE.Flow

end
