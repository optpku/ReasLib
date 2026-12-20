/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.Embedding.Rellich.Basic
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.BallExtensionEstimates
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.SobolevSpace.Witnesses
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace DifferentialGeometry.Analysis.Sobolev

private theorem eLpNorm_two_le_of_lintegral_le
    {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {f : α → F} {A : ℝ≥0∞}
    (hf : AEStronglyMeasurable f μ)
    (hA : ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ (2 : ℝ) ∂μ ≤ A) :
    eLpNorm f 2 μ ≤ A ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hf]
  simpa using ENNReal.rpow_le_rpow hA (by norm_num : (0 : ℝ) ≤ 1 / 2)

variable {d : ℕ} [NeZero d]

theorem rellich_kondrachov_W12_seq_unitBall
    (u : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : ∀ n, DeGiorgi.MemW1pWitness 2 (u n) (Metric.ball 0 1))
    {R : ℝ}
    (hfun : ∀ n, eLpNorm (u n) 2 (volume.restrict (Metric.ball 0 1)) ≤
      ENNReal.ofReal R)
    (hgrad : ∀ n, eLpNorm (hu n).weakGrad 2 (volume.restrict (Metric.ball 0 1)) ≤
      ENNReal.ofReal R) :
    ∃ (φ : ℕ → ℕ) (v : EuclideanSpace ℝ (Fin d) → ℝ), StrictMono φ ∧
      MemLp v 2 (volume.restrict (Metric.ball 0 1)) ∧
      Tendsto (fun n => eLpNorm (fun x => u (φ n) x - v x) 2
        (volume.restrict (Metric.ball 0 1))) atTop (𝓝 0) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let B : Set E := Metric.ball 0 1
  let Ω : Set E := Metric.ball 0 3
  let U (n : ℕ) := DeGiorgi.unitBallExtension (u n)
  let hu' (n : ℕ) : DeGiorgi.MemW1pWitness (ENNReal.ofReal (2 : ℝ)) (u n) B :=
    { memLp := by simpa using (hu n).memLp
      weakGrad := (hu n).weakGrad
      weakGrad_component_memLp := fun i => by simpa using (hu n).weakGrad_component_memLp i
      isWeakGrad := (hu n).isWeakGrad }
  have hext (n : ℕ) := DeGiorgi.exists_unitBall_W1p_extension (p := (2 : ℝ))
    (by norm_num) (hu' n)
  choose hw hcpt heq hfb hgb using hext
  let hwΩ (n : ℕ) : DeGiorgi.MemW1pWitness 2 (U n) Ω :=
    { memLp := by
        simpa using ((hw n).restrict Metric.isOpen_ball (subset_univ Ω)).memLp
      weakGrad := (hw n).weakGrad
      weakGrad_component_memLp := fun i => by
        simpa only [DeGiorgi.MemW1pWitness.restrict, ENNReal.ofReal_ofNat] using
          ((hw n).restrict Metric.isOpen_ball (subset_univ Ω)).weakGrad_component_memLp i
      isWeakGrad := ((hw n).restrict Metric.isOpen_ball (subset_univ Ω)).isWeakGrad }
  have hsup (n : ℕ) : tsupport (U n) ⊆ Ω := by
    have hs : tsupport (U n) ⊆ Metric.closedBall (0 : E) 2 := by
      apply closure_minimal _ Metric.isClosed_closedBall
      intro x hx
      by_contra hn
      have hnorm : 2 ≤ ‖x‖ := by
        simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hn
        exact hn.le
      exact hx (DeGiorgi.unitBallExtension_eq_zero_of_two_le_norm hnorm)
    exact hs.trans (Metric.closedBall_subset_ball (by norm_num))
  have hU (n : ℕ) : DeGiorgi.MemW01p 2 (U n) Ω := by
    have hmem : DeGiorgi.MemW1p (ENNReal.ofReal (2 : ℝ)) (U n) Ω := by
      simpa using (hwΩ n).memW1p
    simpa using DeGiorgi.memW01p_of_memW1p_of_tsupport_subset Metric.isOpen_ball
      (by norm_num : (1 : ℝ) < 2) hmem (hcpt n) (hsup n)
  let A : ℝ≥0∞ := (ENNReal.ofReal R) ^ (2 : ℝ)
  let F : ℝ≥0∞ := DeGiorgi.CUnitBallExtensionFun d * A
  let G : ℝ≥0∞ := A + DeGiorgi.CUnitBallExtensionGrad d 2 * (A + A)
  let S : ℝ≥0∞ := F ^ (1 / 2 : ℝ) + G ^ (1 / 2 : ℝ)
  have hA : A ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  have hF : F ≠ ∞ := by
    simp only [F, DeGiorgi.CUnitBallExtensionFun]
    exact ENNReal.mul_ne_top (by simp) hA
  have hG : G ≠ ∞ := by
    dsimp only [G, DeGiorgi.CUnitBallExtensionGrad]
    exact ENNReal.add_ne_top.mpr ⟨hA, ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by norm_num)))
      (ENNReal.add_ne_top.mpr ⟨hA, hA⟩)⟩
  have hS : S ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.rpow_ne_top_of_nonneg (by norm_num) hF,
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) hG⟩
  have hfunpow (n : ℕ) :
      (∫⁻ x in B, (ENNReal.ofReal |u n x|) ^ (2 : ℝ)) ≤ A := by
    have hn := DeGiorgi.lintegral_rpow_norm_eq_eLpNorm_pow
      (μ := volume.restrict B) (f := u n) (by norm_num : (0 : ℝ) < 2)
      (hu n).memLp.aestronglyMeasurable
    norm_num only [ENNReal.ofReal_ofNat] at hn
    simpa only [Real.norm_eq_abs] using
      hn.le.trans (ENNReal.rpow_le_rpow (hfun n) (by norm_num : (0 : ℝ) ≤ 2))
  have hgradpow (n : ℕ) :
      (∫⁻ x in B, (ENNReal.ofReal ‖(hu n).weakGrad x‖) ^ (2 : ℝ)) ≤ A := by
    have hn := DeGiorgi.lintegral_rpow_norm_eq_eLpNorm_pow
      (μ := volume.restrict B) (f := (hu n).weakGrad) (by norm_num : (0 : ℝ) < 2)
      (hu n).weakGrad_memLp.aestronglyMeasurable
    norm_num only [ENNReal.ofReal_ofNat] at hn
    exact hn.le.trans (ENNReal.rpow_le_rpow (hgrad n) (by norm_num : (0 : ℝ) ≤ 2))
  have hUF (n : ℕ) : eLpNorm (U n) 2 volume ≤ F ^ (1 / 2 : ℝ) := by
    apply eLpNorm_two_le_of_lintegral_le
      (by simpa only [Measure.restrict_univ] using (hw n).memLp.aestronglyMeasurable)
    simp only [Real.norm_eq_abs]
    exact (hfb n).trans (mul_le_mul' le_rfl (hfunpow n))
  have hWG (n : ℕ) : eLpNorm (hw n).weakGrad 2 volume ≤ G ^ (1 / 2 : ℝ) := by
    apply eLpNorm_two_le_of_lintegral_le
      (by simpa only [Measure.restrict_univ] using (hw n).weakGrad_memLp.aestronglyMeasurable)
    exact (hgb n).trans (add_le_add (hgradpow n)
      (mul_le_mul' le_rfl (add_le_add (hfunpow n) (hgradpow n))))
  have hboundfun (n : ℕ) : eLpNorm (U n) 2 (volume.restrict Ω) ≤ ENNReal.ofReal S.toReal := by
    rw [ENNReal.ofReal_toReal hS]
    exact ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hUF n)).trans
      (le_add_right le_rfl)
  have hboundgrad (n : ℕ) :
      eLpNorm (hwΩ n).weakGrad 2 (volume.restrict Ω) ≤ ENNReal.ofReal S.toReal := by
    rw [ENNReal.ofReal_toReal hS]
    exact ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hWG n)).trans
      (le_add_left le_rfl)
  obtain ⟨φ, v, hφ, ht⟩ := rellich_kondrachov_W01p_seq_of_witness Metric.isOpen_ball
    Metric.isBounded_ball (by norm_num) hU hwΩ hboundfun hboundgrad
  have hBΩ : B ⊆ Ω := Metric.ball_subset_ball (by norm_num)
  have hv : TendstoInLp 2 (volume.restrict B) (u ∘ φ) v := by
    refine (ht.mono_measure (Measure.restrict_mono_set volume hBΩ)).congr
      (fun n => ?_) EventuallyEq.rfl
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact heq (φ n) x hx
  exact ⟨φ, v, hφ, hv.memLp, hv.tendsto_eLpNorm⟩

theorem rellich_kondrachov_W12_seq_unitBall_coordinates
    {ι : Type*} [Finite ι]
    (u : ι → ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : ∀ i n, DeGiorgi.MemW1pWitness 2 (u i n) (Metric.ball 0 1))
    (R : ι → ℝ)
    (hfun : ∀ i n, eLpNorm (u i n) 2 (volume.restrict (Metric.ball 0 1)) ≤
      ENNReal.ofReal (R i))
    (hgrad : ∀ i n, eLpNorm (hu i n).weakGrad 2
      (volume.restrict (Metric.ball 0 1)) ≤ ENNReal.ofReal (R i)) :
    ∃ (φ : ℕ → ℕ) (v : ι → EuclideanSpace ℝ (Fin d) → ℝ), StrictMono φ ∧
      (∀ i, MemLp (v i) 2 (volume.restrict (Metric.ball 0 1))) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun x => u i (φ n) x - v i x) 2
        (volume.restrict (Metric.ball 0 1))) atTop (𝓝 0) := by
  refine exists_diagonal_extraction_lp (s := u) (μ := fun _ => volume.restrict (Metric.ball 0 1))
    (p := 2) ?_
  intro i ψ _
  obtain ⟨σ, v, hσ, hv, ht⟩ := rellich_kondrachov_W12_seq_unitBall
    (fun n => u i (ψ n)) (fun n => hu i (ψ n))
    (fun n => hfun i (ψ n)) (fun n => hgrad i (ψ n))
  exact ⟨σ, hσ, v, hv, ht⟩

theorem rellich_kondrachov_W12_seq_unitBall_euclidean
    {ι : Type*} [Fintype ι]
    (u : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι)
    (hu : ∀ i n, DeGiorgi.MemW1pWitness 2 (fun x => u n x i) (Metric.ball 0 1))
    (R : ι → ℝ)
    (hfun : ∀ i n, eLpNorm (fun x => u n x i) 2
      (volume.restrict (Metric.ball 0 1)) ≤ ENNReal.ofReal (R i))
    (hgrad : ∀ i n, eLpNorm (hu i n).weakGrad 2
      (volume.restrict (Metric.ball 0 1)) ≤ ENNReal.ofReal (R i)) :
    ∃ (φ : ℕ → ℕ) (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι),
      StrictMono φ ∧ MemLp v 2 (volume.restrict (Metric.ball 0 1)) ∧
      Tendsto (fun n => eLpNorm (fun x => u (φ n) x - v x) 2
        (volume.restrict (Metric.ball 0 1))) atTop (𝓝 0) := by
  obtain ⟨φ, w, hφ, hw, ht⟩ := rellich_kondrachov_W12_seq_unitBall_coordinates
    (fun i n x => u n x i) hu R hfun hgrad
  let v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι :=
    fun x => WithLp.toLp 2 (fun i => w i x)
  have h : TendstoInLp 2 (volume.restrict (Metric.ball 0 1)) (u ∘ φ) v :=
    TendstoInLp.of_eval_piLp fun i =>
      tendstoInLp_iff_tendsto_eLpNorm.mpr ⟨fun n => (hu i (φ n)).memLp, hw i, ht i⟩
  exact ⟨φ, v, hφ, h.memLp, h.tendsto_eLpNorm⟩

theorem rellich_kondrachov_W12_seq_unitBall_euclidean_closed_image
    {ι : Type*} [Fintype ι]
    (u : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι)
    (hu : ∀ i n, DeGiorgi.MemW1pWitness 2 (fun x => u n x i) (Metric.ball 0 1))
    (R : ι → ℝ)
    (hfun : ∀ i n, eLpNorm (fun x => u n x i) 2
      (volume.restrict (Metric.ball 0 1)) ≤ ENNReal.ofReal (R i))
    (hgrad : ∀ i n, eLpNorm (hu i n).weakGrad 2
      (volume.restrict (Metric.ball 0 1)) ≤ ENNReal.ofReal (R i))
    {K : Set (EuclideanSpace ℝ ι)} (hK : IsClosed K)
    (huK : ∀ n, ∀ᵐ x ∂volume.restrict (Metric.ball 0 1), u n x ∈ K) :
    ∃ (φ : ℕ → ℕ) (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι),
      StrictMono φ ∧ MemLp v 2 (volume.restrict (Metric.ball 0 1)) ∧
      Tendsto (fun n => eLpNorm (fun x => u (φ n) x - v x) 2
        (volume.restrict (Metric.ball 0 1))) atTop (𝓝 0) ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball 0 1),
        Tendsto (fun n => u (φ n) x) atTop (𝓝 (v x))) ∧
      ∀ᵐ x ∂volume.restrict (Metric.ball 0 1), v x ∈ K := by
  obtain ⟨φ, v, hφ, hv, hlim⟩ := rellich_kondrachov_W12_seq_unitBall_euclidean
    u hu R hfun hgrad
  have hmeasure := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0) hlim
  obtain ⟨ψ, hψ, hae⟩ := hmeasure.exists_seq_tendsto_ae
  refine ⟨φ ∘ ψ, v, hφ.comp hψ, hv, hlim.comp hψ.tendsto_atTop, hae, ?_⟩
  filter_upwards [hae, ae_all_iff.mpr huK] with x hx hKx
  exact hK.mem_of_tendsto hx (Eventually.of_forall fun n => hKx (φ (ψ n)))

end DifferentialGeometry.Analysis.Sobolev
