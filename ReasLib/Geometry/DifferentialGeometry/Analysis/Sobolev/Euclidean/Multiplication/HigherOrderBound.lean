/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.Manifold.ContMDiff.Extension
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.FirstOrderBound

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Sobolev
namespace Euclidean

variable {d : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin d)

section LeibnizQuant

theorem wkpNorm_smul_smooth_bounded_le
    (k : ℕ) {p : ℝ≥0∞} (hp_one : 1 ≤ p) (hp_top : p ≠ ∞)
    {Ω : Set E} (hΩ_open : IsOpen Ω)
    {η : E → ℝ}
    (hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η)
    {C : ℝ} (hC_nonneg : 0 ≤ C)
    (hη_bound : ∀ j ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j η x‖ ≤ C) :
    ∃ K : ℝ, 0 < K ∧ ∀ {u : E → ℝ}, MemWkp (d := d) k p u Ω →
      iteratedWeakSobolevNorm (d := d) k p (fun x => η x * u x) Ω ≤
        ENNReal.ofReal K * iteratedWeakSobolevNorm (d := d) k p u Ω := by
  classical
  induction k generalizing η with
  | zero =>
      exact wkpNorm_smul_smooth_bounded_le_one (k := 0) (Nat.zero_le _)
        hp_one hp_top hΩ_open hη_smooth hC_nonneg hη_bound
  | succ k ih =>
      have hη_bound_k : ∀ j ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j η x‖ ≤ C :=
        fun j hj x hx => hη_bound j (hj.trans (Nat.le_succ _)) x hx
      obtain ⟨K_eta, hK_eta_pos, hK_eta_bound⟩ :=
        ih hη_smooth hη_bound_k
      have h_partial_eta_smooth : ∀ i : Fin d, ContDiff ℝ (⊤ : ℕ∞)
          (fun x : E => (fderiv ℝ η x) (EuclideanSpace.single i 1)) := fun i =>
        contDiff_partial_eta (d := d) hη_smooth i
      have h_partial_eta_bound : ∀ i : Fin d, ∀ j ≤ k, ∀ x ∈ Ω,
          ‖iteratedFDeriv ℝ j
            (fun x : E => (fderiv ℝ η x) (EuclideanSpace.single i 1)) x‖ ≤ C := by
        intro i j hj x hx
        calc
          ‖iteratedFDeriv ℝ j
              (fun x : E => (fderiv ℝ η x) (EuclideanSpace.single i 1)) x‖
              ≤ ‖iteratedFDeriv ℝ (j + 1) η x‖ :=
                norm_iteratedFDeriv_partial_le (d := d) hη_smooth i j x
          _ ≤ C := hη_bound (j + 1) (Nat.succ_le_succ hj) x hx
      have h_partial_eta_ih : ∀ i : Fin d, ∃ K' : ℝ, 0 < K' ∧
          ∀ {u : E → ℝ}, MemWkp (d := d) k p u Ω →
            iteratedWeakSobolevNorm (d := d) k p
              (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x) Ω ≤
              ENNReal.ofReal K' * iteratedWeakSobolevNorm (d := d) k p u Ω := fun i =>
        ih (h_partial_eta_smooth i) (h_partial_eta_bound i)
      let K_pi : Fin d → ℝ := fun i => (h_partial_eta_ih i).choose
      have hK_pi_pos : ∀ i : Fin d, 0 < K_pi i := fun i =>
        (h_partial_eta_ih i).choose_spec.1
      have hK_pi_bound : ∀ i : Fin d, ∀ {u : E → ℝ}, MemWkp (d := d) k p u Ω →
          iteratedWeakSobolevNorm (d := d) k p
            (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x) Ω ≤
            ENNReal.ofReal (K_pi i) * iteratedWeakSobolevNorm (d := d) k p u Ω := fun i =>
        (h_partial_eta_ih i).choose_spec.2
      set K_partial_sum : ℝ := ∑ i : Fin d, K_pi i with hKPS_def
      have hK_partial_sum_nn : 0 ≤ K_partial_sum :=
        Finset.sum_nonneg fun i _ => (hK_pi_pos i).le
      set K_final : ℝ := C + K_eta + K_partial_sum + 1 with hKf_def
      have hK_final_pos : 0 < K_final := by
        rw [hKf_def]
        linarith [hK_eta_pos, hK_partial_sum_nn]
      refine ⟨K_final, hK_final_pos, ?_⟩
      intro u hu
      have hηu_W : MemWkp (d := d) (k + 1) p (fun x => η x * u x) Ω :=
        MemWkp.smul_smooth_bounded (d := d) (k + 1) hp_one hΩ_open hη_smooth hη_bound hu
      rw [wkpNorm_succ_eq_eLpNorm_add_sum_partial (d := d) k p Ω (fun x => η x * u x)]
      rw [wkpNorm_succ_eq_eLpNorm_add_sum_partial (d := d) k p Ω u]
      have h0 : ∀ x ∈ Ω, ‖η x‖ ≤ C := by
        intro x hx
        have h := hη_bound 0 (Nat.zero_le _) x hx
        rwa [norm_iteratedFDeriv_zero] at h
      have h_eta_u_eLp_le : eLpNorm (fun x => η x * u x) p (volume.restrict Ω) ≤
          ENNReal.ofReal C * eLpNorm u p (volume.restrict Ω) :=
        eLpNorm_eta_mul_le (d := d) hΩ_open h0 u
          (hη_smooth.continuous.aestronglyMeasurable.mul
            hu.memLp.aestronglyMeasurable)
      have h_partial_bound : ∀ i : Fin d,
          iteratedWeakSobolevNorm (d := d) k p
            (chosenWeakPartialOrZero (d := d) p i (fun x => η x * u x) Ω) Ω ≤
          ENNReal.ofReal K_eta *
            iteratedWeakSobolevNorm (d := d) k p (chosenWeakPartialOrZero (d := d) p i u Ω) Ω +
          ENNReal.ofReal (K_pi i) * iteratedWeakSobolevNorm (d := d) k p u Ω := by
        intro i
        have h0' : ∀ x ∈ Ω, ‖η x‖ ≤ C := h0
        have h1' : ∀ x ∈ Ω, ‖fderiv ℝ η x‖ ≤ C := by
          intro x hx
          have h := hη_bound 1 (Nat.succ_le_succ (Nat.zero_le _)) x hx
          rwa [norm_iteratedFDeriv_one] at h
        have hu_W1p : DeGiorgi.MemW1p (d := d) p u Ω := hu.memW1p
        have hae := chosenWeakPartialOrZero_smul_smooth_bounded_ae (d := d) hp_one hΩ_open
          hη_smooth h0' h1' hu_W1p i
        rw [wkpNorm_congr_ae (d := d) hp_one hΩ_open hae]
        have h_du_mem : MemWkp (d := d) k p (chosenWeakPartialOrZero (d := d) p i u Ω) Ω :=
          hu.chosenWeakPartial_mem i
        have h_eta_du_mem : MemWkp (d := d) k p
            (fun x => η x * chosenWeakPartialOrZero (d := d) p i u Ω x) Ω :=
          MemWkp.smul_smooth_bounded (d := d) k hp_one hΩ_open hη_smooth hη_bound_k h_du_mem
        have hu_at_k : MemWkp (d := d) k p u Ω := hu.le_succ
        have h_dei_u_mem : MemWkp (d := d) k p
            (fun x => (fderiv ℝ η x) (EuclideanSpace.single i 1) * u x) Ω :=
          MemWkp.smul_smooth_bounded (d := d) k hp_one hΩ_open
            (h_partial_eta_smooth i) (h_partial_eta_bound i) hu_at_k
        have h_triangle := wkpNorm_add_le (d := d) hp_one hΩ_open h_eta_du_mem h_dei_u_mem
        refine h_triangle.trans ?_
        refine add_le_add ?_ ?_
        · exact hK_eta_bound h_du_mem
        · exact hK_pi_bound i hu_at_k
      have h_sum_bound :
          (∑ i : Fin d,
            iteratedWeakSobolevNorm (d := d) k p
              (chosenWeakPartialOrZero (d := d) p i (fun x => η x * u x) Ω) Ω) ≤
          ENNReal.ofReal K_eta *
            (∑ i : Fin d,
              iteratedWeakSobolevNorm (d := d) k p (chosenWeakPartialOrZero (d := d) p i u Ω) Ω) +
          ENNReal.ofReal K_partial_sum * iteratedWeakSobolevNorm (d := d) k p u Ω := by
        calc
          (∑ i : Fin d,
            iteratedWeakSobolevNorm (d := d) k p
              (chosenWeakPartialOrZero (d := d) p i (fun x => η x * u x) Ω) Ω)
              ≤ ∑ i : Fin d,
                (ENNReal.ofReal K_eta *
                  iteratedWeakSobolevNorm (d := d) k p (chosenWeakPartialOrZero (d := d) p i u Ω) Ω +
                ENNReal.ofReal (K_pi i) * iteratedWeakSobolevNorm (d := d) k p u Ω) :=
              Finset.sum_le_sum (fun i _ => h_partial_bound i)
          _ = (∑ i : Fin d, ENNReal.ofReal K_eta *
                iteratedWeakSobolevNorm (d := d) k p (chosenWeakPartialOrZero (d := d) p i u Ω) Ω) +
              ∑ i : Fin d, ENNReal.ofReal (K_pi i) * iteratedWeakSobolevNorm (d := d) k p u Ω := by
              rw [Finset.sum_add_distrib]
          _ = ENNReal.ofReal K_eta *
                (∑ i : Fin d,
                  iteratedWeakSobolevNorm (d := d) k p (chosenWeakPartialOrZero (d := d) p i u Ω) Ω) +
              (∑ i : Fin d, ENNReal.ofReal (K_pi i)) *
                iteratedWeakSobolevNorm (d := d) k p u Ω := by
              rw [Finset.mul_sum, ← Finset.sum_mul]
          _ = ENNReal.ofReal K_eta *
                (∑ i : Fin d,
                  iteratedWeakSobolevNorm (d := d) k p (chosenWeakPartialOrZero (d := d) p i u Ω) Ω) +
              ENNReal.ofReal K_partial_sum * iteratedWeakSobolevNorm (d := d) k p u Ω := by
              congr 1
              rw [hKPS_def]
              rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => (hK_pi_pos i).le)]
      have h_lhs_bound :
          eLpNorm (fun x => η x * u x) p (volume.restrict Ω) +
          ∑ i : Fin d,
            iteratedWeakSobolevNorm (d := d) k p
              (chosenWeakPartialOrZero (d := d) p i (fun x => η x * u x) Ω) Ω ≤
          ENNReal.ofReal C * eLpNorm u p (volume.restrict Ω) +
          (ENNReal.ofReal K_eta *
            (∑ i : Fin d,
              iteratedWeakSobolevNorm (d := d) k p (chosenWeakPartialOrZero (d := d) p i u Ω) Ω) +
          ENNReal.ofReal K_partial_sum * iteratedWeakSobolevNorm (d := d) k p u Ω) :=
        add_le_add h_eta_u_eLp_le h_sum_bound
      refine h_lhs_bound.trans ?_
      set S_lp : ℝ≥0∞ := eLpNorm u p (volume.restrict Ω) with hSlp_def
      set S_part : ℝ≥0∞ := ∑ i : Fin d,
        iteratedWeakSobolevNorm (d := d) k p (chosenWeakPartialOrZero (d := d) p i u Ω) Ω with hSpart_def
      have hu_at_k_norm_le_succ :
          iteratedWeakSobolevNorm (d := d) k p u Ω ≤ S_lp + S_part := by
        rw [hSlp_def, hSpart_def]
        rw [show S_lp + S_part = eLpNorm u p (volume.restrict Ω) +
            ∑ i : Fin d, iteratedWeakSobolevNorm (d := d) k p
              (chosenWeakPartialOrZero (d := d) p i u Ω) Ω from rfl]
        rw [← wkpNorm_succ_eq_eLpNorm_add_sum_partial (d := d) k p Ω u]
        unfold iteratedWeakSobolevNorm
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro j hj
          rw [Finset.mem_range] at hj ⊢; omega
        · intros _ _ _; exact bot_le
      have hC_plus_KPS_le_K_final : ENNReal.ofReal C + ENNReal.ofReal K_partial_sum ≤
          ENNReal.ofReal K_final := by
        rw [← ENNReal.ofReal_add hC_nonneg hK_partial_sum_nn]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hKf_def]
        linarith [hK_eta_pos]
      have hK_eta_plus_KPS_le_K_final : ENNReal.ofReal K_eta + ENNReal.ofReal K_partial_sum ≤
          ENNReal.ofReal K_final := by
        rw [← ENNReal.ofReal_add hK_eta_pos.le hK_partial_sum_nn]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [hKf_def]
        linarith [hC_nonneg]
      have h_main_calc :
          ENNReal.ofReal C * S_lp +
          (ENNReal.ofReal K_eta * S_part +
          ENNReal.ofReal K_partial_sum * iteratedWeakSobolevNorm (d := d) k p u Ω) ≤
          ENNReal.ofReal K_final * (S_lp + S_part) := by
        have h_KPS_u_le :
            ENNReal.ofReal K_partial_sum * iteratedWeakSobolevNorm (d := d) k p u Ω ≤
            ENNReal.ofReal K_partial_sum * (S_lp + S_part) :=
          mul_le_mul_of_nonneg_left hu_at_k_norm_le_succ bot_le
        have h_combine_S_lp :
            ENNReal.ofReal C * S_lp + ENNReal.ofReal K_partial_sum * S_lp =
            (ENNReal.ofReal C + ENNReal.ofReal K_partial_sum) * S_lp := by
          rw [add_mul]
        have h_combine_S_part :
            ENNReal.ofReal K_eta * S_part + ENNReal.ofReal K_partial_sum * S_part =
            (ENNReal.ofReal K_eta + ENNReal.ofReal K_partial_sum) * S_part := by
          rw [add_mul]
        calc
          ENNReal.ofReal C * S_lp +
            (ENNReal.ofReal K_eta * S_part +
            ENNReal.ofReal K_partial_sum * iteratedWeakSobolevNorm (d := d) k p u Ω)
              ≤ ENNReal.ofReal C * S_lp +
                (ENNReal.ofReal K_eta * S_part +
                ENNReal.ofReal K_partial_sum * (S_lp + S_part)) := by
              gcongr
          _ = ENNReal.ofReal C * S_lp +
                (ENNReal.ofReal K_eta * S_part +
                (ENNReal.ofReal K_partial_sum * S_lp +
                  ENNReal.ofReal K_partial_sum * S_part)) := by
              rw [mul_add]
          _ = (ENNReal.ofReal C * S_lp + ENNReal.ofReal K_partial_sum * S_lp) +
              (ENNReal.ofReal K_eta * S_part + ENNReal.ofReal K_partial_sum * S_part) := by
              ring
          _ = (ENNReal.ofReal C + ENNReal.ofReal K_partial_sum) * S_lp +
              (ENNReal.ofReal K_eta + ENNReal.ofReal K_partial_sum) * S_part := by
              rw [h_combine_S_lp, h_combine_S_part]
          _ ≤ ENNReal.ofReal K_final * S_lp + ENNReal.ofReal K_final * S_part := by
              exact add_le_add
                (mul_le_mul_of_nonneg_right hC_plus_KPS_le_K_final bot_le)
                (mul_le_mul_of_nonneg_right hK_eta_plus_KPS_le_K_final bot_le)
          _ = ENNReal.ofReal K_final * (S_lp + S_part) := by rw [mul_add]
      exact h_main_calc

end LeibnizQuant

theorem exists_uniform_iteratedFDeriv_bound_of_smooth_compactSupport
    {η : E → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hη_compact : HasCompactSupport η)
    (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ∀ j ≤ m, ‖iteratedFDeriv ℝ j η x‖ ≤ C := by
  classical
  have h_per_j : ∀ j, ∃ Cj : ℝ, 0 ≤ Cj ∧
      ∀ x : E, ‖iteratedFDeriv ℝ j η x‖ ≤ Cj := by
    intro j
    have h_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x => iteratedFDeriv ℝ j η x) := by
      have h := hη.iteratedFDeriv_right' (m := (⊤ : ℕ∞)) (i := j)
      simpa using h
    have h_support : HasCompactSupport (fun x => iteratedFDeriv ℝ j η x) :=
      hη_compact.iteratedFDeriv (𝕜 := ℝ) j
    obtain ⟨M, hM⟩ := h_support.exists_bound_of_continuous h_smooth.continuous
    refine ⟨max 0 M, le_max_left _ _, ?_⟩
    intro x
    exact (hM x).trans (le_max_right _ _)
  let Cj : ℕ → ℝ := fun j => Classical.choose (h_per_j j)
  have hCj_nn : ∀ j, 0 ≤ Cj j := fun j => (Classical.choose_spec (h_per_j j)).1
  have hCj_bound : ∀ j, ∀ x : E, ‖iteratedFDeriv ℝ j η x‖ ≤ Cj j := fun j =>
    (Classical.choose_spec (h_per_j j)).2
  have h_nonempty : (Finset.range (m + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  let C : ℝ := (Finset.range (m + 1)).sup' h_nonempty Cj
  have hC_ge : ∀ j ∈ Finset.range (m + 1), Cj j ≤ C := fun j hj =>
    Finset.le_sup' Cj hj
  have hC_nn : 0 ≤ C :=
    le_trans (hCj_nn 0) (hC_ge 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _)))
  refine ⟨C, hC_nn, ?_⟩
  intro x j hj
  have hj_mem : j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  exact le_trans (hCj_bound j x) (hC_ge j hj_mem)

/-- The multiplier only needs to agree with a smooth function on the compact set
supporting the input. In particular it may be truncated at its boundary. -/
theorem wkpNorm_mul_le_of_eqOn_compact
    (k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {Ω K : Set E} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {a c : E → ℝ} (ha : ContDiffOn ℝ (⊤ : ℕ∞) a Ω) (hc : EqOn a c K) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ, MemWkp (d := d) k p u Ω →
      u =ᵐ[volume.restrict (Ω \ K)] (fun _ => 0) →
      MemWkp (d := d) k p (fun x => c x * u x) Ω ∧
        iteratedWeakSobolevNorm (d := d) k p (fun x => c x * u x) Ω ≤
          ENNReal.ofReal C * iteratedWeakSobolevNorm (d := d) k p u Ω := by
  obtain ⟨b, hb, hbc, _, he⟩ := ha.contMDiffOn.exists_compactSupport_extension hK hΩ hKΩ
  obtain ⟨B, hB, hbB⟩ :=
    exists_uniform_iteratedFDeriv_bound_of_smooth_compactSupport hb.contDiff hbc k
  have hbound : ∀ j ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j b x‖ ≤ B :=
    fun j hj x _ => hbB x j hj
  obtain ⟨C, hC, hCu⟩ := wkpNorm_smul_smooth_bounded_le k hp hp' hΩ hb.contDiff hB hbound
  refine ⟨C, hC, fun u hu hz => ?_⟩
  have heq : (fun x => b x * u x) =ᵐ[volume.restrict Ω] (fun x => c x * u x) := by
    have hzero := (ae_restrict_iff' (hΩ.measurableSet.diff hK.measurableSet)).mp hz
    filter_upwards [ae_restrict_mem hΩ.measurableSet, ae_restrict_of_ae hzero] with x hx h
    by_cases h' : x ∈ K
    · rw [(he.filter_mono (nhds_le_nhdsSet h')).eq_of_nhds, hc h']
    · rw [show u x = 0 from h ⟨hx, h'⟩, mul_zero, mul_zero]
  refine ⟨(MemWkp_congr_ae hp hΩ heq).mp
    (MemWkp.smul_smooth_bounded k hp hΩ hb.contDiff hbound hu), ?_⟩
  rw [← wkpNorm_congr_ae hp hΩ heq]
  exact hCu hu

/-- A smooth coefficient on an open set acts boundedly on Sobolev functions
vanishing almost everywhere off a fixed compact subset. No bound on the
coefficient near the boundary of the open set is needed. -/
theorem wkpNorm_mul_contDiffOn_le_of_ae_zero_off_compact
    (k : ℕ) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp' : p ≠ ∞)
    {Ω K : Set E} (hΩ : IsOpen Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {a : E → ℝ} (ha : ContDiffOn ℝ (⊤ : ℕ∞) a Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ, MemWkp (d := d) k p u Ω →
      u =ᵐ[volume.restrict (Ω \ K)] (fun _ => 0) →
      MemWkp (d := d) k p (fun x => a x * u x) Ω ∧
        iteratedWeakSobolevNorm (d := d) k p (fun x => a x * u x) Ω ≤
          ENNReal.ofReal C * iteratedWeakSobolevNorm (d := d) k p u Ω := by
  exact wkpNorm_mul_le_of_eqOn_compact k hp hp' hΩ hK hKΩ ha (fun _ _ => rfl)

end Euclidean
end Sobolev
end Analysis
end DifferentialGeometry
