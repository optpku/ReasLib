/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Campanato
import ReasLib.Geometry.DifferentialGeometry.Analysis.Asymptotics.PowerDecay
import ReasLib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

local notation "E" => EuclideanSpace ℝ (Fin 2)

theorem campanato_bound_of_weak_gradient_energy
    {Ω : Set E} {u : E → ℝ} (hu : DeGiorgi.MemW1pWitness 2 u Ω)
    {x₀ : E} {R α C : ℝ} (hball : Metric.ball x₀ R ⊆ Ω) (hC : 0 ≤ C)
    (henergy : ∀ b : DeGiorgi.CampanatoBall x₀ R,
      (∫ x in Metric.ball b.center b.radius, ‖hu.weakGrad x‖ ^ 2) ≤
        C * b.radius ^ (2 * α)) :
    DeGiorgi.HasCampanatoBound u x₀ R α
      (DeGiorgi.CPoincVal 2 * Real.sqrt (C / Real.pi)) := by
  apply (campanato_bound_of_weak_gradient_energy_sharp hu hball hC henergy).mono
  rw [DeGiorgi.CPoincVal_two]
  exact mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg _)

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem exists_uniform_local_holder_representative_of_dyadic_energy_bound
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ < 1) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧
      ∀ (N : ℕ) (B : ℝ), 0 ≤ B → ∀ x₀ : V, ‖x₀‖ < 1 →
        ∃ r H : ℝ, 0 < r ∧ 0 ≤ H ∧ ball x₀ r ⊆ ball (0 : V) 1 ∧
          ∀ (f : V → ℝ) (hw : DeGiorgi.MemW1pWitness 2 f (ball 0 1)),
            (∀ (b : V) (R : ℝ), 0 < R → ‖b‖ + R < 1 → ∀ k : ℕ,
              (∫ x in ball b (R / 2 ^ (N + k)), ‖hw.weakGrad x‖ ^ 2) ≤ θ ^ k * B) →
            ∃ w : V → ℝ, w =ᵐ[volume.restrict (ball x₀ r)] f ∧
              ContinuousOn w (ball x₀ (r / 2)) ∧
              ∀ x ∈ ball x₀ (r / 2), ∀ y ∈ ball x₀ (r / 2),
                ‖w x - w y‖ ≤ H * ‖x - y‖ ^ α := by
  let σ : ℝ := max θ (1 / 2)
  have hσ : 0 < σ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _)
  have hσ1 : σ < 1 := max_lt hθ1 (by norm_num)
  have hloghalf : Real.log (1 / 2 : ℝ) < 0 := Real.log_neg (by norm_num) (by norm_num)
  let q : ℝ := Real.log σ / Real.log (1 / 2 : ℝ)
  have hq : 0 < q := div_pos_of_neg_of_neg (Real.log_neg hσ hσ1) hloghalf
  have hq1 : q ≤ 1 := (div_le_one_of_neg hloghalf).mpr
    (Real.log_le_log (by norm_num) (le_max_right _ _))
  have hpow : (1 / 2 : ℝ) ^ q = σ := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have he : Real.log (1 / 2 : ℝ) * q = Real.log σ := by
      dsimp only [q]
      field_simp [hloghalf.ne]
    rw [he, Real.exp_log hσ]
  let α : ℝ := q / 2
  have hα : 0 < α := half_pos hq
  have hα1 : α ≤ 1 := by dsimp only [α]; linarith
  have hαq : 2 * α = q := by dsimp only [α]; ring
  refine ⟨α, hα, hα1, ?_⟩
  intro N B hB x₀ hx₀
  let R₀ : ℝ := (1 - ‖x₀‖) / 4
  have hR₀ : 0 < R₀ := div_pos (sub_pos.mpr hx₀) (by norm_num)
  let S : ℝ := R₀ / 2 ^ N
  have hS : 0 < S := div_pos hR₀ (by positivity)
  have hSR : S ≤ R₀ := div_le_self hR₀.le (one_le_pow₀ (by norm_num))
  have hmargin : ‖x₀‖ + 2 * R₀ < 1 := by dsimp only [R₀]; linarith
  have hbase (b : V) (hb : b ∈ ball x₀ S) : ‖b‖ + R₀ < 1 := by
    have hn : ‖b‖ ≤ dist b x₀ + ‖x₀‖ := by
      simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (b - x₀) x₀
    have hd := mem_ball.mp hb
    linarith
  have hball : ball x₀ S ⊆ ball (0 : V) 1 := by
    intro b hb
    rw [mem_ball, dist_zero_right]
    have hh := hbase b hb
    linarith
  let C : ℝ := B / ((1 / 2 : ℝ) * S) ^ q
  have hC : 0 ≤ C := div_nonneg hB (Real.rpow_nonneg (by positivity) q)
  have h4 : 0 ≤ 4 * C := by positivity
  let H := 2 * campanatoFactor (volume : Measure V) 2 (4 * C) *
    ((1 - 2 ^ (-α))⁻¹ + 2 ^ α)
  have hH : 0 ≤ H := IsCampanatoOn.holder_constant_nonneg h4 volume 2 hα
  refine ⟨S, H, hS, hH, hball, ?_⟩
  intro f hw hdyadic
  have hpower (b : V) (hb : b ∈ ball x₀ S) :
      ∀ s ∈ Ioc (0 : ℝ) S, (∫ x in ball b s, ‖hw.weakGrad x‖ ^ 2) ≤ C * s ^ q := by
    have hbin : ‖b‖ + R₀ < 1 := hbase b hb
    have hsub : ball b S ⊆ ball (0 : V) 1 := by
      intro x hx
      have hn : ‖x‖ ≤ dist x b + ‖b‖ := by
        simpa only [dist_eq_norm, sub_add_cancel] using norm_add_le (x - b) b
      have hd := mem_ball.mp hx
      exact mem_ball.mpr (by rw [dist_zero_right]; linarith)
    have hi0 : IntegrableOn (fun x => ‖hw.weakGrad x‖ ^ 2) (ball (0 : V) 1) :=
      hw.weakGrad_memLp.norm.integrable_sq
    have hi : IntegrableOn (fun x => ‖hw.weakGrad x‖ ^ 2) (ball b S) := hi0.mono_set hsub
    have hmono : MonotoneOn (fun s => ∫ x in ball b s, ‖hw.weakGrad x‖ ^ 2) (Ioc (0 : ℝ) S) := by
      intro a ha c hc hac
      exact setIntegral_mono_set (hi.mono_set (ball_subset_ball hc.2))
        (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall (ball_subset_ball hac))
    have hdec (k : ℕ) : (∫ x in ball b ((1 / 2 : ℝ) ^ k * S), ‖hw.weakGrad x‖ ^ 2) ≤
        ((1 / 2 : ℝ) ^ q) ^ k * B := by
      have hscale : (1 / 2 : ℝ) ^ k * S = R₀ / 2 ^ (N + k) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow,
          show S = R₀ / 2 ^ N from rfl, pow_add, div_mul_eq_div_div, div_eq_mul_inv]
        ring
      rw [hscale, hpow]
      exact (hdyadic b R₀ hR₀ hbin k).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hθ (le_max_left _ _) k) hB)
    exact DifferentialGeometry.Analysis.radius_power_bound_of_geometric_decay
      (by norm_num) (by norm_num) hS hq.le hB hmono hdec
  have hcamp : IsCampanatoOn volume f x₀ S 2 α (4 * C) := by
    rw [← DeGiorgi.CPoincVal_two]
    apply isCampanatoOn_of_weak_gradient_energy hw hball
    intro b
    have hb : b.center ∈ ball x₀ S := b.subset_ball (mem_ball_self b.radius_pos)
    simpa [hαq] using hpower b.center hb b.radius ⟨b.radius_pos, b.radius_le⟩
  obtain ⟨w, hwae, hbound⟩ := hcamp.exists_holder_representative (by norm_num) h4 hα hS
  exact ⟨w, hwae, ContinuousOn.of_dist_le_rpow hH hα (fun x hx y hy => by
      simpa only [dist_eq_norm] using hbound x hx y hy),
    hbound⟩

end DifferentialGeometry.Analysis.Sobolev.Euclidean

end
