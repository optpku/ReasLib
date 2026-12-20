/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.Poincare
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.Oscillation.Campanato
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

section

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

private theorem isCampanatoOn_of_energy_comparison
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set V} {u : V → F} (hu : MemLp u 2 (volume.restrict Ω))
    {x₀ : V} {R α C : ℝ} (hball : Metric.ball x₀ R ⊆ Ω)
    {e : DeGiorgi.CampanatoBall x₀ R → ℝ}
    (henergy : ∀ b, e b ≤ C * b.radius ^ ((d : ℝ) - 2 + 2 * α))
    (hcomp : ∀ b : DeGiorgi.CampanatoBall x₀ R,
      (∫ x in Metric.ball b.center b.radius,
        ‖u x - ⨍ y in Metric.ball b.center b.radius, u y‖ ^ 2) ≤
          DeGiorgi.CPoincVal d * b.radius ^ 2 * e b) :
    IsCampanatoOn volume u x₀ R 2 α (DeGiorgi.CPoincVal d * C) := by
  refine IsCampanatoOn.of_integral_sq hu hball ?_
  intro x r hr hrR hs
  let b : DeGiorgi.CampanatoBall x₀ R := ⟨(x, r), hr, hrR, hs⟩
  have hp : 0 ≤ DeGiorgi.CPoincVal d := zero_le_one.trans (DeGiorgi.one_le_CPoincVal d)
  refine (hcomp b).trans ((mul_le_mul_of_nonneg_left (henergy b)
    (mul_nonneg hp (sq_nonneg _))).trans_eq ?_)
  change DeGiorgi.CPoincVal d * r ^ 2 * (C * r ^ ((d : ℝ) - 2 + 2 * α)) = _
  rw [finrank_euclideanSpace_fin, show (d : ℝ) + 2 * α = 2 + ((d : ℝ) - 2 + 2 * α) by ring,
    Real.rpow_add hr 2, Real.rpow_two]
  ring

theorem isCampanatoOn_of_weak_gradient_energy
    {Ω : Set V} {u : V → ℝ} (hu : DeGiorgi.MemW1pWitness 2 u Ω)
    {x₀ : V} {R α C : ℝ} (hball : Metric.ball x₀ R ⊆ Ω)
    (henergy : ∀ b : DeGiorgi.CampanatoBall x₀ R,
      (∫ x in Metric.ball b.center b.radius, ‖hu.weakGrad x‖ ^ 2) ≤
        C * b.radius ^ ((d : ℝ) - 2 + 2 * α)) :
    IsCampanatoOn volume u x₀ R 2 α (DeGiorgi.CPoincVal d * C) := by
  refine isCampanatoOn_of_energy_comparison hu.memLp hball henergy fun b => ?_
  simp only [Real.norm_eq_abs, sq_abs]
  exact integral_sub_average_sq_le_CPoincVal_mul_radius_sq_mul_weakGrad b.radius_pos
    (hu.restrict Metric.isOpen_ball (b.subset_ball.trans hball))

/-- A single estimate for all target coordinates, without a factor depending
on the number of components. -/
theorem isCampanatoOn_of_vector_gradient_energy
    {ι : Type*} [Fintype ι] {Ω : Set V} {u : V → EuclideanSpace ℝ ι}
    (hu : ∀ i, DeGiorgi.MemW1pWitness 2 (fun x => u x i) Ω)
    {x₀ : V} {R α C : ℝ} (hball : Metric.ball x₀ R ⊆ Ω)
    (henergy : ∀ b : DeGiorgi.CampanatoBall x₀ R,
      (∑ i, ∫ x in Metric.ball b.center b.radius, ‖(hu i).weakGrad x‖ ^ 2) ≤
        C * b.radius ^ ((d : ℝ) - 2 + 2 * α)) :
    IsCampanatoOn volume u x₀ R 2 α (DeGiorgi.CPoincVal d * C) := by
  have hm : MemLp u 2 (volume.restrict Ω) := MemLp.of_eval_piLp fun i => (hu i).memLp
  exact isCampanatoOn_of_energy_comparison hm hball henergy fun b =>
    integral_norm_sub_average_sq_le_CPoincVal_mul_radius_sq_mul_weakGrad b.radius_pos
      fun i => (hu i).restrict Metric.isOpen_ball (b.subset_ball.trans hball)

end

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem campanato_bound_of_isCampanatoOn
    {u : E → ℝ} {x₀ : E} {R α C : ℝ} (h : IsCampanatoOn volume u x₀ R 2 α C)
    (hC : 0 ≤ C) : DeGiorgi.HasCampanatoBound u x₀ R α (Real.sqrt (C / Real.pi)) := by
  intro b
  have hm := (h b.radius_pos b.radius_le b.subset_ball).1
  let _ : IsFiniteMeasure (volume.restrict (Metric.ball b.center b.radius)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  refine ⟨hm.integrable (by norm_num), ?_⟩
  have hvol : volume.real (Metric.ball (0 : E) 1) = Real.pi := by
    simp [Measure.real, EuclideanSpace.volume_ball_fin_two, Real.pi_pos.le]
  have hmean := h.meanOscillation_le (by norm_num) hC b.radius_pos b.radius_le b.subset_ball
  unfold DeGiorgi.campanatoBallValue
  rw [Real.inv_rpow b.radius_pos.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos b.radius_pos _),
    mul_comm, Real.sqrt_eq_rpow, one_div]
  simpa only [hvol, Real.norm_eq_abs] using hmean

theorem campanato_bound_of_mean_square_decay
    {Ω : Set E} {u : E → ℝ} (hu : MemLp u 2 (volume.restrict Ω))
    {x₀ : E} {R α C : ℝ} (hball : Metric.ball x₀ R ⊆ Ω) (hC : 0 ≤ C)
    (henergy : ∀ b : DeGiorgi.CampanatoBall x₀ R,
      (∫ x in Metric.ball b.center b.radius,
        (u x - ⨍ y in Metric.ball b.center b.radius, u y) ^ 2) ≤
        C * b.radius ^ (2 + 2 * α)) :
    DeGiorgi.HasCampanatoBound u x₀ R α (Real.sqrt (C / Real.pi)) := by
  refine campanato_bound_of_isCampanatoOn (IsCampanatoOn.of_integral_sq hu hball ?_) hC
  intro x r hr hrR hs
  let b : DeGiorgi.CampanatoBall x₀ R := ⟨(x, r), hr, hrR, hs⟩
  simpa only [finrank_euclideanSpace_fin, Nat.cast_ofNat, Real.norm_eq_abs, sq_abs]
    using! henergy b

theorem campanato_bound_of_weak_gradient_energy_sharp
    {Ω : Set E} {u : E → ℝ} (hu : DeGiorgi.MemW1pWitness 2 u Ω)
    {x₀ : E} {R α C : ℝ} (hball : Metric.ball x₀ R ⊆ Ω) (hC : 0 ≤ C)
    (henergy : ∀ b : DeGiorgi.CampanatoBall x₀ R,
      (∫ x in Metric.ball b.center b.radius, ‖hu.weakGrad x‖ ^ 2) ≤
        C * b.radius ^ (2 * α)) :
    DeGiorgi.HasCampanatoBound u x₀ R α
      (2 * Real.sqrt (C / Real.pi)) := by
  have h := isCampanatoOn_of_weak_gradient_energy (C := C) (α := α) hu hball
    (by simpa using henergy)
  rw [DeGiorgi.CPoincVal_two] at h
  have he := campanato_bound_of_isCampanatoOn h (by positivity)
  rwa [mul_div_assoc, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by norm_num] at he

theorem exists_campanato_bound_of_weak_gradient_energy
    {Ω : Set E} {u : E → ℝ} (hu : DeGiorgi.MemW1pWitness 2 u Ω)
    {x₀ : E} {R α C : ℝ} (hball : Metric.ball x₀ R ⊆ Ω) (hC : 0 ≤ C)
    (henergy : ∀ b : DeGiorgi.CampanatoBall x₀ R,
      (∫ x in Metric.ball b.center b.radius, ‖hu.weakGrad x‖ ^ 2) ≤
        C * b.radius ^ (2 * α)) :
    ∃ Ccamp : ℝ, 0 ≤ Ccamp ∧ DeGiorgi.HasCampanatoBound u x₀ R α Ccamp := by
  exact ⟨_, mul_nonneg (by norm_num) (Real.sqrt_nonneg _),
    campanato_bound_of_weak_gradient_energy_sharp hu hball hC henergy⟩

variable {ι : Type*} [Fintype ι]
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "F" => EuclideanSpace ℝ ι

theorem exists_holder_representative_of_component_campanato_bounds
    {w : V → F} {x₀ : V} {R α : ℝ}
    (hR : 0 < R) (hα : 0 < α) (hα1 : α ≤ 1)
    (hcamp : ∀ i : ι, ∃ C : ℝ, DeGiorgi.HasCampanatoBound (fun x => w x i) x₀ R α C) :
    ∃ (v : V → F) (C : ℝ), 0 ≤ C ∧
      (v =ᵐ[volume.restrict (Metric.ball x₀ R)] w) ∧
      ∀ x ∈ Metric.ball x₀ (R / 2), ∀ y ∈ Metric.ball x₀ (R / 2),
        ‖v x - v y‖ ≤ C * ‖x - y‖ ^ α := by
  classical
  choose Ci hCi using hcamp
  choose vi hviAE hviH using fun i =>
    DeGiorgi.campanato_implies_holder hα hα1 hR (hCi i)
  let v : V → F := fun x => WithLp.toLp 2 fun i => vi i x
  let H := fun i => max (DeGiorgi.CCampanatoHolder 2 α * Ci i) 0
  let C := Real.sqrt (∑ i : ι, H i ^ 2)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  refine ⟨v, C, hC, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr hviAE] with x hx
    ext i
    exact hx i
  · intro x hx y hy
    have hbound (i : ι) : |vi i x - vi i y| ≤ H i * ‖x - y‖ ^ α :=
      (hviH i x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (norm_nonneg _) _))
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC
      (Real.rpow_nonneg (norm_nonneg _) _))).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ i : ι, (vi i x - vi i y) ^ 2) ≤ (C * ‖x - y‖ ^ α) ^ 2
    calc
      (∑ i : ι, (vi i x - vi i y) ^ 2) ≤ ∑ i : ι, (H i * ‖x - y‖ ^ α) ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hh := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (le_max_right _ _)
          (Real.rpow_nonneg (norm_nonneg _) _))).mpr (hbound i)
        simpa only [sq_abs] using hh
      _ = (C * ‖x - y‖ ^ α) ^ 2 := by
        simp only [mul_pow]
        rw [← Finset.sum_mul]
        dsimp only [C]
        rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (H i))]

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end
