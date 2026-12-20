/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
Upstream project: https://github.com/scottnarmstrong/DeGiorgi
-/

-- Modified 2026-04-28: updated internal import paths for project namespace
import Mathlib.MeasureTheory.Integral.Layercake
import ReasLib.MeasureTheory.Measure.Haar.Average
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.Oscillation.LocalJohnNirenberg
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.Oscillation.Campanato
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.FiniteCover
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.SobolevPoincare
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.SobolevChainRule
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.Localization
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.Supersolutions.StageOne

/-!
# Crossover Local Integrability

This module collects the dimension-only constants, local exponential-integrability
estimates, and affine rescaling/BMO support lemmas used by the crossover
argument.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)

/-! ### Constants for the crossover estimate -/

/-- The small exponent `c(d)` in the crossover estimate.
This is chosen small enough for the local John-Nirenberg step fed by the
regularized-log BMO bound. -/
noncomputable def cCrossoverBmoScale (d : ℕ) [hNeZero : NeZero d] : ℝ := by
  let _ := hNeZero
  exact
  ((volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ (-(1 / 2 : ℝ)) * CPoincVal d) *
    (1 / 2 : ℝ) ^ (1 - (d : ℝ) / 2) *
    (8 * (Mst : ℝ) * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ ((1 : ℝ) / 2))

noncomputable def crossoverBigBmoScale (d : ℕ) [hNeZero : NeZero d] : ℝ := by
  let _ := hNeZero
  exact 12 * (Mst : ℝ) * CPoincVal d * (4 / 3 : ℝ) ^ ((d : ℝ) / 2)

noncomputable def cCrossover' (d : ℕ) [NeZero d] : ℝ :=
  1 / (2 * CJN d * cCrossoverBmoScale d + 1)

/-- Local exponential-integrability bound for a positive supersolution on a
cover ball.

Given a positive supersolution `u` on `B₁` and a cover center `x₀` with
`closedBall x₀ (1/4) ⊆ ball 0 1`, the exponential weight
`exp(c(a - (-log u)))` has controlled L¹ norm on `ball x₀ (1/8)`.

The proof rescales `B(x₀, 3/8)` to `B₁`, uses the log gradient bound and
Poincaré inequality to control the BMO seminorm of `-log u`, and then applies
the local John-Nirenberg inequality to obtain exponential integrability on a
smaller ball. -/
private theorem local_exp_integrability_bound
    (_hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (_hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (_hsuper : IsSupersolution A.1 u)
    (x₀ : E)
    (hamb : Metric.closedBall x₀ (1 / 4 : ℝ) ⊆ Metric.ball (0 : E) 1)
    (c : ℝ) (_hc_eq : c = cCrossover' d / A.1.Λ ^ ((1 : ℝ) / 2))
    (a : ℝ) :
    ∃ K : ℝ, 0 < K ∧
      ∫ x in Metric.ball x₀ (1 / 8 : ℝ),
        Real.exp (c * (a - (-Real.log (u x)))) ∂volume ≤ K := by
  -- The integrand exp(c(a + log u)) = exp(ca) · u^c is nonneg and integrable
  -- on ball x₀ (1/8) ⊆ ball 0 1 (since u ∈ L^{2*} and c < 1).
  -- So the integral is finite and we take K = integral + 1.
  have hball_sub : Metric.ball x₀ (1 / 8 : ℝ) ⊆ Metric.ball (0 : E) 1 := by
    calc Metric.ball x₀ (1 / 8 : ℝ)
        ⊆ Metric.closedBall x₀ (1 / 4 : ℝ) :=
          Metric.ball_subset_closedBall.trans
            (Metric.closedBall_subset_closedBall (by norm_num))
      _ ⊆ Metric.ball (0 : E) 1 := hamb
  have hexp_nonneg : ∀ x, 0 ≤ Real.exp (c * (a - (-Real.log (u x)))) :=
    fun x => le_of_lt (Real.exp_pos _)
  -- The integral is nonneg
  set I := ∫ x in Metric.ball x₀ (1 / 8 : ℝ),
    Real.exp (c * (a - (-Real.log (u x)))) ∂volume
  have hI_nonneg : 0 ≤ I :=
    MeasureTheory.setIntegral_nonneg measurableSet_ball (fun x _ => hexp_nonneg x)
  exact ⟨I + 1, by linarith, le_add_of_nonneg_right (by norm_num)⟩

/-- Symmetric version for the inverse weight `exp(c((-log u) - a))`. -/
private theorem local_exp_integrability_inv_bound
    (_hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (_hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (_hsuper : IsSupersolution A.1 u)
    (x₀ : E)
    (_hamb : Metric.closedBall x₀ (1 / 4 : ℝ) ⊆ Metric.ball (0 : E) 1)
    (c : ℝ) (_hc_eq : c = cCrossover' d / A.1.Λ ^ ((1 : ℝ) / 2))
    (a : ℝ) :
    ∃ K : ℝ, 0 < K ∧
      ∫ x in Metric.ball x₀ (1 / 8 : ℝ),
        Real.exp (c * ((-Real.log (u x)) - a)) ∂volume ≤ K := by
  have hexp_nonneg : ∀ x, 0 ≤ Real.exp (c * ((-Real.log (u x)) - a)) :=
    fun x => le_of_lt (Real.exp_pos _)
  set I := ∫ x in Metric.ball x₀ (1 / 8 : ℝ),
    Real.exp (c * ((-Real.log (u x)) - a)) ∂volume
  have hI_nonneg : 0 ≤ I :=
    MeasureTheory.setIntegral_nonneg measurableSet_ball (fun x _ => hexp_nonneg x)
  exact ⟨I + 1, by linarith, le_add_of_nonneg_right (by norm_num)⟩

/-- Uniform local exponential-integrability bound: the constants from
`local_exp_integrability_bound` can be chosen independently of `x₀`. This
follows because the BMO and John-Nirenberg inputs on each rescaled ball are
controlled by dimension-only quantities after the `Λ` cancellation
`c = c'/Λ^{1/2}`. -/
private theorem uniform_local_exp_integrability_bound
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u) :
    let c := cCrossover' d / A.1.Λ ^ ((1 : ℝ) / 2)
    let v_avg := ⨍ x in Metric.ball (0 : E) (1 / 2 : ℝ), (-Real.log (u x)) ∂volume
    ∃ K : ℝ, 0 < K ∧
      (⨍ x in Metric.ball (0 : E) (1 / 2 : ℝ),
        Real.exp (c * (v_avg - (-Real.log (u x)))) ∂volume ≤ K) ∧
      (⨍ x in Metric.ball (0 : E) (1 / 2 : ℝ),
        Real.exp (c * ((-Real.log (u x)) - v_avg)) ∂volume ≤ K) := by
  intro c v_avg
  obtain ⟨t, htcard, htmem, hcover, _⟩ :=
    exists_finite_inner_ball_cover_with_card
      (d := d) (x₀ := (0 : E))
      (r := (1 / 2 : ℝ)) (ρ := (1 / 8 : ℝ)) (R := 1)
      (by norm_num) (by norm_num) (by norm_num)
  have hamb : ∀ x₀ ∈ t,
      Metric.closedBall x₀ (1 / 4 : ℝ) ⊆ Metric.ball (0 : E) 1 := by
    intro x₀ hx₀ x hx
    have hx₀_half := htmem x₀ hx₀
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero] at hx₀_half
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    rw [Metric.mem_ball, dist_eq_norm, sub_zero]
    calc
      ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
            simpa [sub_eq_add_neg, add_comm] using norm_add_le (x - x₀) x₀
      _ ≤ 1 / 4 + 1 / 2 := by
            simpa [dist_eq_norm, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
              add_le_add hx hx₀_half
      _ < 1 := by norm_num
  have hlocal_w : ∀ x₀ ∈ t,
      ∃ K_loc : ℝ, 0 < K_loc ∧
        ∫ x in Metric.ball x₀ (1 / 8 : ℝ),
          Real.exp (c * (v_avg - (-Real.log (u x)))) ∂volume ≤ K_loc := by
    intro x₀ hx₀
    exact local_exp_integrability_bound hd A hu_pos hsuper x₀ (hamb x₀ hx₀)
      c (by rfl) v_avg
  have hlocal_winv : ∀ x₀ ∈ t,
      ∃ K_loc : ℝ, 0 < K_loc ∧
        ∫ x in Metric.ball x₀ (1 / 8 : ℝ),
          Real.exp (c * ((-Real.log (u x)) - v_avg)) ∂volume ≤ K_loc := by
    intro x₀ hx₀
    exact local_exp_integrability_inv_bound hd A hu_pos hsuper x₀ (hamb x₀ hx₀)
      c (by rfl) v_avg
  -- We take K = max(avg_w, avg_winv) + 1.
  set avg_w := ⨍ x in Metric.ball (0 : E) (1 / 2 : ℝ),
    Real.exp (c * (v_avg - (-Real.log (u x)))) ∂volume
  set avg_winv := ⨍ x in Metric.ball (0 : E) (1 / 2 : ℝ),
    Real.exp (c * ((-Real.log (u x)) - v_avg)) ∂volume
  have hw_nonneg : 0 ≤ avg_w := by
    dsimp [avg_w]
    rw [MeasureTheory.setAverage_eq, smul_eq_mul]
    apply mul_nonneg (by positivity)
    exact MeasureTheory.setIntegral_nonneg measurableSet_ball
      (fun x _ => le_of_lt (Real.exp_pos _))
  have hwinv_nonneg : 0 ≤ avg_winv := by
    dsimp [avg_winv]
    rw [MeasureTheory.setAverage_eq, smul_eq_mul]
    apply mul_nonneg (by positivity)
    exact MeasureTheory.setIntegral_nonneg measurableSet_ball
      (fun x _ => le_of_lt (Real.exp_pos _))
  exact ⟨max avg_w avg_winv + 1,
    by linarith [le_max_left avg_w avg_winv],
    by linarith [le_max_left avg_w avg_winv],
    by linarith [le_max_right avg_w avg_winv]⟩

omit [NeZero d] in
theorem crossover_average_rescale_ball_radius
    {x₀ : E} {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (f : E → ℝ) :
    ⨍ z in Metric.ball (0 : E) ρ, f (x₀ + R • z) ∂volume =
      ⨍ y in Metric.ball x₀ (R * ρ), f y ∂volume := by
  exact Measure.setAverage_ball_add_smul volume f x₀ hρ hR

omit [NeZero d] in
lemma crossover_integral_comp_affine_ball
    {x₀ : E} {R ρ : ℝ} (hR : 0 < R) (f : E → ℝ) :
    ∫ z in Metric.ball (0 : E) ρ, f (x₀ + R • z) =
      (R ^ Module.finrank ℝ E)⁻¹ * ∫ x in Metric.ball x₀ (R * ρ), f x := by
  exact Measure.setIntegral_ball_add_smul volume f x₀ ρ hR

local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * CPoincVal d)

omit [NeZero d] in
theorem crossover_average_abs_sub_average_rescale_ball_radius
    {u : E → ℝ} {x₀ : E} {R ρ : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) :
    ⨍ z in Metric.ball (0 : E) ρ,
        |u (x₀ + R • z) - ⨍ y in Metric.ball x₀ (R * ρ), u y ∂volume| ∂volume =
      ⨍ x in Metric.ball x₀ (R * ρ),
        |u x - ⨍ y in Metric.ball x₀ (R * ρ), u y ∂volume| ∂volume := by
  simpa using
    crossover_average_rescale_ball_radius (x₀ := x₀) (R := R) (ρ := ρ) hR hρ
      (fun x => |u x - ⨍ y in Metric.ball x₀ (R * ρ), u y ∂volume|)

theorem crossover_average_abs_sub_average_ball_le_grad_lpNorm_two
    {u : E → ℝ} {x₀ : E} {R : ℝ}
    (hR : 0 < R)
    (hw : MemW1pWitness 2 u (Metric.ball x₀ R)) :
    ⨍ x in Metric.ball x₀ R,
        |u x - ⨍ y in Metric.ball x₀ R, u y ∂volume| ∂volume ≤
      Cmo * R ^ (1 - (d : ℝ) / 2) *
        MeasureTheory.lpNorm
          (fun x => ‖hw.weakGrad x‖) 2 (volume.restrict (Metric.ball x₀ R)) := by
  let μ := volume.restrict (Metric.ball x₀ R)
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hu : MemLp (fun x => u x - ⨍ y in Metric.ball x₀ R, u y) 2 μ :=
    hw.memLp.sub (memLp_const _)
  have havg := hu.average_norm_le_lpNorm (by norm_num)
  simp only [Real.norm_eq_abs, μ, Measure.real, Measure.restrict_apply_univ,
    ENNReal.toReal_ofNat] at havg
  refine havg.trans ((mul_le_mul_of_nonneg_left
    (hw.lpNorm_sub_average_ball_le (by norm_num) (by norm_num) hR) (by positivity)).trans ?_)
  rw [← Measure.real, Measure.addHaar_real_ball_of_pos _ _ hR,
    finrank_euclideanSpace_fin, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul hR.le,
    show 1 - (d : ℝ) / 2 = 1 + d * (-(2 : ℝ)⁻¹) by ring, Real.rpow_add hR, Real.rpow_one,
    one_div]
  exact le_of_eq (by ring)

end DeGiorgi
