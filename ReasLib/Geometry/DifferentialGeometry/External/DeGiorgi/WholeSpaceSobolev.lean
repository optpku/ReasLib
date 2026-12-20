/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
Upstream project: https://github.com/scottnarmstrong/DeGiorgi
-/

-- Modified 2026-04-28: updated internal import paths for project namespace
import Mathlib
import ReasLib.Analysis.Calculus.Gradient.Euclidean
import ReasLib.MeasureTheory.Function.LpConvergence

/-!
# Chapter 02: Whole-Space Sobolev

This module develops the whole-space Sobolev inequality used later in the local
iteration arguments.

The main export is `DeGiorgi.sobolev_of_approx`.
-/

noncomputable section


open MeasureTheory Filter
open scoped ENNReal NNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ## Section 1: Sobolev Constant -/

/-- The Sobolev constant for the general `W^{1,p} -> L^{p*}` embedding,
extracted from Mathlib. -/
noncomputable def CGns (d : ℕ) [hNeZero : NeZero d] (p : ℝ) : ℝ :=
  let _ := hNeZero
  ↑(MeasureTheory.SNormLESNormFDerivOfEqConst (F := ℝ)
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) p)

theorem C_gns_nonneg (d : ℕ) [NeZero d] (p : ℝ) : 0 ≤ CGns d p :=
  NNReal.coe_nonneg _

/-! ## Section 2: Exponent Arithmetic -/

private lemma sobolev_exp_pos {p : ℝ} (hp : 1 ≤ p) (hpd : p < (d : ℝ)) :
    0 < (d : ℝ) * p / ((d : ℝ) - p) := by
  apply div_pos
  · exact mul_pos (Nat.cast_pos.mpr (NeZero.pos d)) (by linarith)
  · linarith

/-- The key exponent relation: `(d*p/(d-p))⁻¹ = p⁻¹ - d⁻¹`. -/
private lemma sobolev_exponent_relation
    {p : ℝ} (hp : 0 < p) (hpd : p < (d : ℝ)) :
    ((d : ℝ) * p / ((d : ℝ) - p))⁻¹ = p⁻¹ - (d : ℝ)⁻¹ := by
  let _ := (inferInstance : NeZero d)
  have hd : (0 : ℝ) < d := lt_trans hp hpd
  rw [inv_div, inv_sub_inv (ne_of_gt hp) (ne_of_gt hd)]
  field_simp

/-- The Sobolev conjugate exponent as `NNReal`, with the relation Mathlib
needs. -/
private lemma sobolev_exponent_nnreal_relation
    {p : ℝ} (hp : 1 ≤ p) (hpd : p < (d : ℝ)) :
    let p_nn : ℝ≥0 := Real.toNNReal p
    let p'_nn : ℝ≥0 := Real.toNNReal ((d : ℝ) * p / ((d : ℝ) - p))
    (p'_nn : ℝ)⁻¹ = (p_nn : ℝ)⁻¹ - (Module.finrank ℝ E : ℝ)⁻¹ := by
  simp only [finrank_euclideanSpace_fin]
  rw [Real.coe_toNNReal _ (by linarith : 0 ≤ p),
    Real.coe_toNNReal _ (sobolev_exp_pos hp hpd).le]
  exact sobolev_exponent_relation (by linarith) hpd

/-! ## Section 3: GNS for Smooth Compactly Supported Functions -/

/-- Sobolev inequality for smooth compactly supported functions at general `p`.
Direct wrapper around Mathlib's `eLpNorm_le_eLpNorm_fderiv_of_eq`. -/
theorem sobolev_smooth {p : ℝ} (hp : 1 ≤ p) (hpd : p < (d : ℝ))
    {u : E → ℝ} (hu : ContDiff ℝ 1 u) (hu_cpt : HasCompactSupport u) :
    eLpNorm u (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) volume ≤
    ENNReal.ofReal (CGns d p) *
      eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) volume := by
  set p_nn : ℝ≥0 := Real.toNNReal p with hp_nn_def
  set p'_nn : ℝ≥0 := Real.toNNReal ((d : ℝ) * p / ((d : ℝ) - p)) with hp'_nn_def
  have hp_nn_ge : (1 : ℝ≥0) ≤ p_nn := by
    rwa [← Real.toNNReal_one, Real.toNNReal_le_toNNReal_iff (by linarith)]
  have hd_pos : 0 < Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin]
    exact NeZero.pos d
  have hrel : (p'_nn : ℝ)⁻¹ = (p_nn : ℝ)⁻¹ - (Module.finrank ℝ E : ℝ)⁻¹ :=
    sobolev_exponent_nnreal_relation hp hpd
  have hmain := MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq
    (F := ℝ) (μ := (volume : Measure E)) hu hu_cpt hp_nn_ge hd_pos hrel
  have hp_real : (p_nn : ℝ) = p := Real.coe_toNNReal p (by linarith)
  have hp_conv : (p_nn : ℝ≥0∞) = ENNReal.ofReal p := by
    simp [p_nn, ENNReal.ofReal, Real.toNNReal]
  have hp'_conv : (p'_nn : ℝ≥0∞) = ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p)) := by
    simp [p'_nn, ENNReal.ofReal, Real.toNNReal]
  rw [hp_conv, hp'_conv, hp_real] at hmain
  calc
    eLpNorm u (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) volume
      ≤ ↑(MeasureTheory.SNormLESNormFDerivOfEqConst (F := ℝ) (μ := (volume : Measure E)) p) *
          eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) volume := hmain
    _ = ENNReal.ofReal (CGns d p) *
          eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) volume := by
        congr 1
        simp only [CGns]
        exact (ENNReal.ofReal_coe_nnreal).symm

/-- Strong convergence of functions and gradients transfers the
constant in the chosen smooth Sobolev estimate. -/
theorem sobolev_of_tendstoInLp {p : ℝ} (hp : 1 ≤ p) (hpd : p < (d : ℝ))
    [Fact (1 ≤ ENNReal.ofReal p)] {u : E → ℝ} {G : E → E} {φ : ℕ → E → ℝ}
    (hs : ∀ n, ContDiff ℝ 1 (φ n)) (hc : ∀ n, HasCompactSupport (φ n))
    (hu : TendstoInLp (ENNReal.ofReal p) volume φ u)
    (hg : TendstoInLp (ENNReal.ofReal p) volume (fun n => gradient (φ n)) G) :
    eLpNorm u (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) volume ≤
      ENNReal.ofReal (CGns d p) * eLpNorm G (ENNReal.ofReal p) volume := by
  refine hu.eLpNorm_le_mul_of_le hg ENNReal.ofReal_ne_top (Eventually.of_forall fun n => ?_)
  have he : eLpNorm (fderiv ℝ (φ n)) (ENNReal.ofReal p) volume =
      eLpNorm (gradient (φ n)) (ENNReal.ofReal p) volume :=
    eLpNorm_congr_norm_ae ((hs n).continuous_fderiv (by simp)).aestronglyMeasurable
      (hg.memLpSeq n).aestronglyMeasurable
      (Eventually.of_forall fun x => (norm_gradient_eq_norm_fderiv _ _).symm)
  rw [← he]
  exact sobolev_smooth hp hpd (hs n) (hc n)

/-- The main whole-space Sobolev inequality for functions approximated by
smooth compactly supported functions. -/
@[deprecated_arg hu_aesm _hu_aesm (since := "2026-12-16"),
  deprecated_arg hG_comp_aesm _hG_comp_aesm (since := "2026-12-16")]
theorem sobolev_of_approx {p : ℝ} (hp : 1 ≤ p) (hpd : p < (d : ℝ))
    {u : E → ℝ} {G : E → E}
    (_hu_aesm : AEStronglyMeasurable u volume)
    (_hG_comp_aesm : ∀ i : Fin d, AEStronglyMeasurable (fun x => G x i) volume)
    (φ : ℕ → E → ℝ)
    (hφ_smooth : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n))
    (hφ_cpt : ∀ n, HasCompactSupport (φ n))
    (hφ_fun : Tendsto (fun n => eLpNorm (fun x => φ n x - u x) (ENNReal.ofReal p) volume)
      atTop (nhds 0))
    (hφ_grad : ∀ i : Fin d, Tendsto (fun n => eLpNorm
      (fun x => (fderiv ℝ (φ n) x) (EuclideanSpace.single i 1) - G x i)
      (ENNReal.ofReal p) volume) atTop (nhds 0)) :
    eLpNorm u (ENNReal.ofReal ((d : ℝ) * p / ((d : ℝ) - p))) volume ≤
    ENNReal.ofReal (CGns d p) *
      eLpNorm (fun x => ‖G x‖) (ENNReal.ofReal p) volume := by
  have : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩
  have hu : TendstoInLp (ENNReal.ofReal p) volume φ u :=
    .of_tendsto_eLpNorm (fun n =>
      (hφ_smooth n).continuous.memLp_of_hasCompactSupport (hφ_cpt n)) hφ_fun
  have hg : TendstoInLp (ENNReal.ofReal p) volume (fun n => gradient (φ n)) G := by
    refine TendstoInLp.of_eval_piLp fun i => ?_
    simp_rw [gradient_apply_eq_fderiv_single]
    exact .of_tendsto_eLpNorm (fun n =>
      (((hφ_smooth n).continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
        ((hφ_cpt n).fderiv_apply ℝ (EuclideanSpace.single i 1))) (hφ_grad i)
  rw [eLpNorm_norm _ hg.memLp.aestronglyMeasurable]
  exact sobolev_of_tendstoInLp hp hpd (fun n => (hφ_smooth n).of_le (by simp)) hφ_cpt hu hg

end DeGiorgi
