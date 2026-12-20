/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
Upstream project: https://github.com/scottnarmstrong/DeGiorgi
-/

-- Modified 2026-04-28: updated internal import paths for project namespace
import ReasLib.Geometry.DifferentialGeometry.External.DeGiorgi.MoserIteration.Sequences
import Mathlib.Topology.MetricSpace.Thickening
import ReasLib.MeasureTheory.Measure.Haar.Affine


/-!
# Moser Cutoff Preparation Basics

This module contains the basic cutoff, derivative, Sobolev-preparation, and local support lemmas
for the Chapter 06 Moser iteration.
-/

noncomputable section

open MeasureTheory Filter

namespace DeGiorgi

variable {d : ℕ} [NeZero d]

local notation "E" => AmbientSpace d

/-- Powered cutoff used in the Moser pre-estimate:
`η · (u_+)^{p/2}`. -/
noncomputable def moserPowerCutoff
    (η u : E → ℝ) (p : ℝ) : E → ℝ :=
  fun x => η x * |max (u x) 0| ^ (p / 2)

omit [NeZero d] in
theorem moserPowerCutoff_tsupport_subset
    {u η : E → ℝ} {p s : ℝ}
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    tsupport (moserPowerCutoff (d := d) η u p) ⊆ Metric.ball (0 : E) s := by
  exact (tsupport_mul_subset_left
    (f := η) (g := fun x => |max (u x) 0| ^ (p / 2))).trans hη_sub_ball

noncomputable def moserFderivVec (η : E → ℝ) : E → E := gradient η

omit [NeZero d] in
lemma moserFderivVec_apply
    {η : E → ℝ} {x : E} (i : Fin d) :
    moserFderivVec η x i = (fderiv ℝ η x) (EuclideanSpace.single i 1) := by
  exact gradient_apply_eq_fderiv_single η x i

omit [NeZero d] in
lemma moser_norm_fderivVec_eq_norm_fderiv
    {η : E → ℝ} {x : E} :
    ‖moserFderivVec η x‖ = ‖fderiv ℝ η x‖ := by
  exact norm_gradient_eq_norm_fderiv η x

omit [NeZero d] in
@[deprecated_arg hf _hf (since := "2026-12-16")]
theorem moser_fderiv_norm_zero_outside_tsupport
    {f : E → ℝ} (_hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {x : E} (hx : x ∉ tsupport f) :
    ‖fderiv ℝ f x‖ = 0 := by
  rw [fderiv_of_notMem_tsupport ℝ hx, norm_zero]

theorem moser_aestronglyMeasurable_matMulE
    {Ω : Set E}
    (A : EllipticCoeff d Ω)
    {G : E → E}
    (hG : AEStronglyMeasurable G (volume.restrict Ω)) :
    AEStronglyMeasurable (fun x => matMulE (A.a x) (G x)) (volume.restrict Ω) := by
  exact A.aestronglyMeasurable_matMulE hG

omit [NeZero d] in
theorem moser_tendsto_eLpNorm_zero_of_dominated
    {μ : Measure E}
    {F : ℕ → E → ℝ} {H : E → ℝ}
    (hH_memLp : MemLp H 2 μ)
    (hF_meas : ∀ n, AEStronglyMeasurable (F n) μ)
    (hdom : ∀ n, ∀ᵐ x ∂μ, |F n x| ≤ H x)
    (hF_ae : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (nhds 0)) :
    Tendsto (fun n => eLpNorm (F n) 2 μ) atTop (nhds 0) := by
  have h := hH_memLp.tendstoInLp_of_dominated (g := fun _ => (0 : ℝ))
    (by simp) hF_meas (fun n => (hdom n).mono fun x hx => hx.trans (le_abs_self _)) hF_ae
  simpa using h.tendsto_eLpNorm_self

theorem one_add_rpow_le_two_rpow_mul_one_add_rpow
    {t p : ℝ} (ht : 0 ≤ t) (hp : 1 ≤ p) :
    (1 + t) ^ p ≤ (2 : ℝ) ^ p * (1 + t ^ p) := by
  by_cases ht1 : t ≤ 1
  · have hbase : 1 + t ≤ 2 := by linarith
    have hpow : (1 + t) ^ p ≤ (2 : ℝ) ^ p := by
      exact Real.rpow_le_rpow (by positivity) hbase (by linarith)
    have hfac : (2 : ℝ) ^ p ≤ (2 : ℝ) ^ p * (1 + t ^ p) := by
      have htp_nonneg : 0 ≤ t ^ p := Real.rpow_nonneg ht p
      nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2) p]
    exact le_trans hpow hfac
  · have ht1' : 1 < t := by linarith
    have hbase : 1 + t ≤ 2 * t := by linarith
    calc
      (1 + t) ^ p ≤ (2 * t) ^ p := by
        exact Real.rpow_le_rpow (by positivity) hbase (by linarith)
      _ = (2 : ℝ) ^ p * t ^ p := by
        rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2) ht]
      _ ≤ (2 : ℝ) ^ p * (1 + t ^ p) := by
        have htp_nonneg : 0 ≤ t ^ p := Real.rpow_nonneg ht p
        have h2_nonneg : 0 ≤ (2 : ℝ) ^ p := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 2) p
        gcongr
        linarith

/-- Local Sobolev estimate expressed using a witness with real exponent. -/
@[deprecated_arg hv_support _hv_support (since := "2026-12-16")]
theorem sobolev_prepare_on_ball
    {x₀ : E} {s : ℝ} {v : E → ℝ}
    (hd : 2 < (d : ℝ))
    (_hs : 0 < s)
    (hvW01 : MemW01p 2 v (Metric.ball x₀ s))
    (_hv_support : tsupport v ⊆ Metric.ball x₀ s) :
    ∃ hwv_real :
      MemW1pWitness (ENNReal.ofReal (2 : ℝ)) v (Metric.ball x₀ s),
      eLpNorm v
          (ENNReal.ofReal ((d : ℝ) * 2 / ((d : ℝ) - 2)))
          (volume.restrict (Metric.ball x₀ s)) ≤
        ENNReal.ofReal (CGns d 2) *
          eLpNorm (fun x => ‖hwv_real.weakGrad x‖) 2
            (volume.restrict (Metric.ball x₀ s)) := by
  let w := hvW01.memW1p.someWitness
  refine ⟨w.castExponent (by simp), ?_⟩
  exact hvW01.sobolev_two Metric.isOpen_ball hd w

alias isSubsolution_restrict_ball := _root_.DeGiorgi.IsSubsolution.restrict_ball

alias affine_preimage_ball_radius := _root_.DeGiorgi.affine_preimage_ball_mul

omit [NeZero d] in
lemma affine_map_volume
    {x₀ : E} {R : ℝ} (hR : 0 < R) :
    Measure.map (fun z : E => x₀ + R • z) (volume : Measure E) =
      ENNReal.ofReal (|R ^ Module.finrank ℝ E|⁻¹) • (volume : Measure E) := by
  simpa only [abs_inv] using Measure.map_add_smul_addHaar volume x₀ hR.ne'

omit [NeZero d] in
lemma affine_map_restrict_ball_radius
    {x₀ : E} {R ρ : ℝ} (hR : 0 < R) :
    Measure.map (fun z : E => x₀ + R • z) (volume.restrict (Metric.ball (0 : E) ρ)) =
      ENNReal.ofReal (|R ^ Module.finrank ℝ E|⁻¹) •
        (volume.restrict (Metric.ball x₀ (R * ρ))) := by
  exact Measure.map_add_smul_restrict_ball volume x₀ hR ρ

omit [NeZero d] in
lemma affine_scale_measure_ne_zero
    {R : ℝ} (hR : 0 < R) :
    ENNReal.ofReal (|R ^ Module.finrank ℝ E|⁻¹) ≠ 0 := by
  rw [ENNReal.ofReal_ne_zero_iff]
  exact inv_pos.mpr (abs_pos.mpr (pow_ne_zero _ hR.ne'))

theorem local_ae_bound_on_halfBall_of_subsolution
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {x₀ : E} {R : ℝ}
    (hR : 0 < R)
    (hball_sub : Metric.closedBall x₀ R ⊆ Metric.ball (0 : E) 1)
    (hsub : IsSubsolution A.1 u)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    ∃ lamStar : ℝ, 0 < lamStar ∧
      ∀ᵐ x ∂(volume.restrict (Metric.ball x₀ (R / 2))), max (u x) 0 ≤ lamStar := by
  let Aball : NormalizedEllipticCoeff d (Metric.ball x₀ R) :=
    ⟨A.1.restrict (Metric.ball_subset_closedBall.trans hball_sub), A.2⟩
  have hsub_ball : IsSubsolution Aball.1 u := by
    simpa [Aball] using
      isSubsolution_restrict_ball (d := d) (Ω := Metric.ball (0 : E) 1)
        Metric.isOpen_ball (c := x₀) (r := R) hR hball_sub hsub
  let huBall : MemW1pWitness 2 u (Metric.ball x₀ R) :=
    hu1.restrict Metric.isOpen_ball (Metric.ball_subset_closedBall.trans hball_sub)
  let huR := huBall.rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) hR
  have hposInt_scaled :
      IntegrableOn
        (fun z => |max (rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) u z) 0| ^ 2)
        (Metric.ball (0 : E) 1) volume := by
    change Integrable _ (volume.restrict (Metric.ball (0 : E) 1))
    refine huR.memLp.pos_part.integrable_sq.congr
      (Filter.Eventually.of_forall ?_)
    intro z
    simp [rescaleToUnitBall, pow_two]
  have hsub_scaled :
      IsSubsolution
        (rescaleNormalizedCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR Aball).1
        (rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) u) := by
    change IsSubsolution (rescaleCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR Aball.1)
      (rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) u)
    exact rescaleToUnitBall_isSubsolution (d := d) (x₀ := x₀) (R := R)
      hR Aball.1 hsub_ball
  obtain ⟨lamStar, hlam_pos, -, hbound_unit⟩ :=
    linfty_subsolution_DeGiorgi_exists_threshold (d := d) hd
      (rescaleNormalizedCoeffToUnitBall (d := d) (x₀ := x₀) (R := R) hR Aball).1
      (u := rescaleToUnitBall (d := d) (x₀ := x₀) (R := R) u)
      hsub_scaled hposInt_scaled
  let T : E → E := fun z => x₀ + R • z
  let hT : E ≃ₜ E :=
    (Homeomorph.smulOfNeZero R hR.ne').trans (Homeomorph.addRight x₀)
  have hT_emb : MeasurableEmbedding T := by
    convert hT.toMeasurableEquiv.measurableEmbedding using 1
    ext z
    simp [hT, T, add_comm]
  have hbound_map :
      ∀ᵐ y ∂ Measure.map T (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))),
        max (u y) 0 ≤ lamStar := by
    exact (hT_emb.ae_map_iff).2 (by simpa [T, rescaleToUnitBall] using hbound_unit)
  have hmap_half :
      Measure.map T (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))) =
        ENNReal.ofReal (|R ^ Module.finrank ℝ E|⁻¹) •
          (volume.restrict (Metric.ball x₀ (R / 2))) := by
    simpa [T, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      affine_map_restrict_ball_radius (d := d) (x₀ := x₀) (R := R) (ρ := (1 / 2 : ℝ)) hR
  rw [hmap_half] at hbound_map
  exact ⟨lamStar, hlam_pos,
    (Measure.ae_ennreal_smul_measure_iff
      (affine_scale_measure_ne_zero (d := d) (R := R) hR)).1 hbound_map⟩

theorem qualitative_bound_on_tsupport_of_subsolution
    (hd : 2 < (d : ℝ))
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u η : E → ℝ} {s : ℝ}
    (_hs : 0 < s) (hs1 : s ≤ 1)
    (hsub : IsSubsolution A.1 u)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    ∃ N0 : ℝ, 0 < N0 ∧
      ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) s)),
        x ∈ tsupport η → max (u x) 0 ≤ N0 := by
  let _ := _hs
  classical
  let K : Set E := tsupport η
  have hη_comp : HasCompactSupport η :=
    hasCompactSupport_of_tsupport_subset_ball (f := η) hη_sub_ball
  have hK_compact : IsCompact K := by
    simpa [K] using hη_comp.isCompact
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    hK_compact.exists_cthickening_subset_open Metric.isOpen_ball hη_sub_ball
  let U : K → Set E := fun y => Metric.ball (y : E) (δ / 2)
  have hU_open : ∀ y : K, IsOpen (U y) := by
    intro y
    exact Metric.isOpen_ball
  have hU_cover : K ⊆ ⋃ y : K, U y := by
    intro x hx
    exact Set.mem_iUnion.2 ⟨⟨x, hx⟩, by
      change x ∈ Metric.ball x (δ / 2)
      exact Metric.mem_ball_self (show 0 < δ / 2 by positivity)⟩
  obtain ⟨t, ht_cover⟩ := hK_compact.elim_finite_subcover U hU_open hU_cover
  have houter_sub (y : K) : Metric.closedBall (y : E) δ ⊆ Metric.ball (0 : E) 1 := by
    exact (Metric.closedBall_subset_cthickening y.2 δ).trans
      (hδ_sub.trans (Metric.ball_subset_ball hs1))
  have hlocal :
      ∀ y : K,
        ∃ lamStar : ℝ, 0 < lamStar ∧
          ∀ᵐ x ∂(volume.restrict (Metric.ball (y : E) (δ / 2))),
            max (u x) 0 ≤ lamStar := by
    intro y
    exact
      local_ae_bound_on_halfBall_of_subsolution (d := d) hd A
        (u := u) (x₀ := (y : E)) (R := δ) hδ_pos (houter_sub y) hsub hu1
  choose lam hlam_pos hlam_ae using hlocal
  have hall_aux :
      ∀ t' : Finset K,
        ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) s)),
          ∀ y ∈ t', x ∈ Metric.ball (y : E) (δ / 2) → max (u x) 0 ≤ lam y := by
    intro t'
    classical
    induction t' using Finset.induction_on with
    | empty =>
        exact Filter.Eventually.of_forall fun _ y hy => False.elim (by simp at hy)
    | @insert y t hy ih =>
        have hy_sub_ball : Metric.ball (y : E) (δ / 2) ⊆ Metric.ball (0 : E) s := by
          have hhalf_le : δ / 2 ≤ δ := by linarith
          exact (Metric.ball_subset_closedBall.trans
            (Metric.closedBall_subset_cthickening y.2 (δ / 2))).trans
              ((Metric.cthickening_mono hhalf_le K).trans hδ_sub)
        have hy_on_Ω :
            ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) s)),
              x ∈ Metric.ball (y : E) (δ / 2) → max (u x) 0 ≤ lam y := by
          have hy_restrict :
              ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) s)).restrict
                  (Metric.ball (y : E) (δ / 2)),
                max (u x) 0 ≤ lam y := by
            simpa [Measure.restrict_restrict_of_subset hy_sub_ball] using hlam_ae y
          exact (ae_restrict_iff' measurableSet_ball).1 hy_restrict
        filter_upwards [hy_on_Ω, ih] with x hx_y hx_t z hz hzmem
        by_cases hzy : z = y
        · subst hzy
          exact hx_y hzmem
        · exact hx_t z (by simpa [hzy] using hz) hzmem
  let N0 : ℝ := 1 + t.sum fun y => lam y
  have hall :
      ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) s)),
        ∀ y ∈ t, x ∈ Metric.ball (y : E) (δ / 2) → max (u x) 0 ≤ lam y :=
    hall_aux t
  refine ⟨N0, by
    dsimp [N0]
    have hsum_nonneg : 0 ≤ t.sum fun y => lam y := by
      exact Finset.sum_nonneg fun y _ => (hlam_pos y).le
    linarith, ?_⟩
  filter_upwards [hall] with x hx_all hxK
  have hx_cover : x ∈ ⋃ y ∈ t, Metric.ball (y : E) (δ / 2) := ht_cover hxK
  rw [Set.mem_iUnion] at hx_cover
  obtain ⟨y, hx_cover⟩ := hx_cover
  rw [Set.mem_iUnion] at hx_cover
  obtain ⟨hy_mem, hxy⟩ := hx_cover
  have hxy_bound : max (u x) 0 ≤ lam y := hx_all y hy_mem hxy
  have hsum_ge : lam y ≤ t.sum fun z => lam z := by
    exact Finset.single_le_sum (fun z _ => (hlam_pos z).le) hy_mem
  have hN0_ge : lam y ≤ N0 := by
    dsimp [N0]
    linarith
  exact hxy_bound.trans hN0_ge

omit [NeZero d] in
theorem exists_lt_one_ball_of_tsupport_subset_ball
    {η : E → ℝ} {s : ℝ}
    (hs : 0 < s)
    (_hs1 : s ≤ 1)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < s ∧ tsupport η ⊆ Metric.ball (0 : E) ρ := by
  let _ := _hs1
  classical
  let K : Set E := tsupport η
  by_cases hK_empty : K = ∅
  · refine ⟨s / 2, by positivity, by linarith, ?_⟩
    simp [K, hK_empty]
  · have hK_compact : IsCompact K := by
      simpa [K] using (hasCompactSupport_of_tsupport_subset_ball (f := η) hη_sub_ball).isCompact
    have hK_nonempty : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hK_empty
    let S : Set ℝ := (fun x : E => ‖x‖) '' K
    have hS_compact : IsCompact S := by
      simpa [S] using hK_compact.image_of_continuousOn continuous_norm.continuousOn
    have hS_nonempty : S.Nonempty := by
      rcases hK_nonempty with ⟨x, hx⟩
      exact ⟨‖x‖, ⟨x, hx, rfl⟩⟩
    obtain ⟨M, hMgreatest⟩ := hS_compact.exists_isGreatest hS_nonempty
    obtain ⟨xM, hxMK, hxMnorm⟩ := hMgreatest.1
    have hM_lt_s : M < s := by
      have hxM_ball : xM ∈ Metric.ball (0 : E) s := hη_sub_ball hxMK
      simpa [hxMnorm, Metric.mem_ball, dist_zero_right] using hxM_ball
    let ρ : ℝ := (M + s) / 2
    refine ⟨ρ, ?_, ?_, ?_⟩
    · dsimp [ρ]
      have hM_nonneg : 0 ≤ M := by
        rcases hK_nonempty with ⟨x, hx⟩
        have hxS : ‖x‖ ∈ S := ⟨x, hx, rfl⟩
        exact le_trans (norm_nonneg _) (hMgreatest.2 hxS)
      linarith
    · dsimp [ρ]
      linarith
    · intro x hxK
      have hxS : ‖x‖ ∈ S := ⟨x, hxK, rfl⟩
      have hnorm_le : ‖x‖ ≤ M := hMgreatest.2 hxS
      have hnorm_lt_ρ : ‖x‖ < ρ := by
        dsimp [ρ]
        linarith
      simpa [Metric.mem_ball, dist_zero_right] using hnorm_lt_ρ

theorem moser_comp_abs_le_linear
    {Φ : ℝ → ℝ}
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ0 : Φ 0 = 0)
    (hΦ'_bdd : ∃ M, ∀ t, |deriv Φ t| ≤ M) :
    ∃ M, 0 ≤ M ∧ ∀ t, |Φ t| ≤ M * |t| := by
  obtain ⟨M, hM⟩ := hΦ'_bdd
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  have hΦ_lip : LipschitzWith (⟨M, hM_nonneg⟩ : NNReal) Φ :=
    lipschitzWith_of_nnnorm_deriv_le (hΦ.differentiable (by simp)) (fun t => by
      change ‖deriv Φ t‖ ≤ M
      simpa only [Real.norm_eq_abs] using hM t)
  refine ⟨M, hM_nonneg, ?_⟩
  intro t
  have ht := hΦ_lip.dist_le_mul t 0
  simp only [Real.dist_eq, hΦ0, sub_zero] at ht
  change |Φ t| ≤ M * |t| at ht
  exact ht

/-- Smooth composition with a bounded derivative, specialized to H¹. -/
noncomputable def MemW1pWitness.compSmoothBounded
    {Ω : Set E} (hΩ : IsOpen Ω)
    {u : E → ℝ} (hu : MemW1pWitness 2 u Ω)
    (Φ : ℝ → ℝ) (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ0 : Φ 0 = 0)
    (hΦ'_bdd : ∃ M, ∀ t, |deriv Φ t| ≤ M) :
    MemW1pWitness 2 (fun x => Φ (u x)) Ω := by
  let w := hu.comp hΩ (by norm_num) (hΦ.of_le (by simp)) hΦ'_bdd.choose_spec hΦ0
  exact { w with weakGrad := fun x => deriv Φ (u x) • hu.weakGrad x }

theorem moser_shiftApprox_on_ball_of_unitBall
    {u : E → ℝ} {s θ : ℝ}
    (_hs : 0 < s) (hs1 : s ≤ 1)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    HasW1pApproximation (Metric.ball (0 : E) s) (fun x => u x - θ)
      (hu1.restrict Metric.isOpen_ball (Metric.ball_subset_ball hs1)).weakGrad 2 := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E) s)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let w := hu1.restrict Metric.isOpen_ball (Metric.ball_subset_ball hs1)
  obtain ⟨φ, hs, hc, h, hg⟩ := (w.subConst Metric.isOpen_ball θ).exists_smooth_approx_of_convex
    (by simp) Metric.isOpen_ball Metric.isBounded_ball (convex_ball _ _)
  refine ⟨φ, fun n => (hs n).of_le (by simp), hc, h.tendsto_eLpNorm, fun i => ?_⟩
  simpa only [Pi.sub_apply, gradient_apply_eq_fderiv_single] using! (hg.eval_piLp i).tendsto_eLpNorm

omit [NeZero d] in
theorem positivePartSub_sub_positivePartSub_eq_min_posPart
    {u : E → ℝ} {N : ℝ} (hN : 0 ≤ N) :
    (fun x => positivePartSub u 0 x - positivePartSub u N x) =
      fun x => min (max (u x) 0) N := by
  funext x
  simp only [positivePartSub, sub_zero, max_def, min_def]
  split_ifs <;> linarith

@[deprecated_arg hs _hs (since := "2026-12-16"), deprecated_arg hN _hN (since := "2026-12-16")]
noncomputable def moserClippedPosPartWitness
    {u : E → ℝ} {s N : ℝ}
    (_hs : 0 < s) (hs1 : s ≤ 1) (_hN : 0 ≤ N)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    MemW1pWitness 2 (fun x => min (max (u x) 0) N) (Metric.ball (0 : E) s) := by
  let huS : MemW1pWitness 2 u (Metric.ball (0 : E) s) :=
    hu1.restrict Metric.isOpen_ball (Metric.ball_subset_ball hs1)
  haveI : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E) s)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  exact huS.clip Metric.isOpen_ball (by norm_num) 0 N

lemma positivePartSub_grad_eq_on_superlevel
    {Ω : Set E}
    [IsFiniteMeasure (volume.restrict Ω)]
    (hΩ : IsOpen Ω)
    {u : E → ℝ} {k : ℝ}
    (hu : MemW1pWitness 2 u Ω)
    (hw_trunc : MemW1pWitness 2 (positivePartSub u k) Ω) :
    ∀ᵐ x ∂(volume.restrict Ω), k < u x → hu.weakGrad x = hw_trunc.weakGrad x := by
  filter_upwards [hu.weakGrad_ae_eq_posPartSub hΩ (by norm_num) hw_trunc] with x hx hu
  simpa [hu] using hx.symm

lemma positivePartSub_grad_zero_on_sublevel
    {Ω : Set E}
    (hΩ : IsOpen Ω)
    {u : E → ℝ} {k : ℝ}
    (hw_trunc : MemW1pWitness 2 (positivePartSub u k) Ω) :
    ∀ᵐ x ∂(volume.restrict Ω), u x ≤ k → hw_trunc.weakGrad x = 0 := by
  filter_upwards [hw_trunc.weakGrad_zero_on_zeroSet hΩ (by norm_num)] with x hx hu
  exact hx (max_eq_right (sub_nonpos.mpr hu))

/-- At the two clipping endpoints the chosen gradient is exactly zero. -/
@[simp] lemma moserClippedPosPartWitness_weakGrad
    {u : E → ℝ} {s N : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hN : 0 ≤ N)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    (moserClippedPosPartWitness hs hs1 hN hu1).weakGrad =
      fun x => if 0 < u x ∧ u x < N then hu1.weakGrad x else 0 := by
  simp only [moserClippedPosPartWitness, MemW1pWitness.clip_weakGrad]
  rfl

lemma moserClippedPosPartWitness_grad_eq_on_midrange
    {u : E → ℝ} {s N : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hN : 0 ≤ N)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) s)),
      0 < u x → u x < N →
        (moserClippedPosPartWitness (d := d) (u := u) (s := s) (N := N) hs hs1 hN hu1).weakGrad x =
          (hu1.restrict Metric.isOpen_ball (Metric.ball_subset_ball hs1)).weakGrad x := by
  exact Eventually.of_forall fun x h h' => by
    simp [h, h', MemW1pWitness.restrict]

lemma moserClippedPosPartWitness_grad_zero_on_nonpos
    {u : E → ℝ} {s N : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hN : 0 ≤ N)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) s)),
      u x ≤ 0 →
        (moserClippedPosPartWitness (d := d) (u := u) (s := s) (N := N) hs hs1 hN hu1).weakGrad x =
          0 := by
  exact Eventually.of_forall fun x h => by simp [h.not_gt]

lemma moserClippedPosPartWitness_grad_zero_on_toplevel
    {u : E → ℝ} {s N : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) (hN : 0 ≤ N)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : E) s)),
      N ≤ u x →
        (moserClippedPosPartWitness (d := d) (u := u) (s := s) (N := N) hs hs1 hN hu1).weakGrad x =
          0 := by
  exact Eventually.of_forall fun x h => by simp [h.not_gt]

/-- Sobolev gain for a power agreeing on a measurable subset with a zero-trace
Sobolev function. Integrability of the improved power is part of the conclusion. -/
theorem MemW01p.moser_integral_le
    {Ω B : Set E} (hd : 2 < (d : ℝ)) (hΩ : IsOpen Ω) (hB : MeasurableSet B)
    (hsub : B ⊆ Ω) {f v : E → ℝ} {p : ℝ}
    (hv : MemW01p 2 v Ω) (w : MemW1pWitness 2 v Ω)
    (he : ∀ x ∈ B, v x = |f x| ^ (p / 2)) :
    IntegrableOn (fun x => |f x| ^ (moserChi d * p)) B ∧
      (∫ x in B, |f x| ^ (moserChi d * p)) ^ (1 / moserChi d) ≤
        (CGns d 2) ^ 2 * ∫ x in Ω, ‖w.weakGrad x‖ ^ 2 := by
  let μ := volume.restrict Ω
  let qexp := (d : ℝ) * 2 / ((d : ℝ) - 2)
  let q := ENNReal.ofReal qexp
  have hχ := moserChi_pos (d := d) hd
  have hq : qexp = moserChi d * 2 := by unfold qexp moserChi; ring
  have hq_pos : 0 < qexp := hq.symm ▸ mul_pos hχ zero_lt_two
  have hg := w.weakGrad_memLp
  have hSob := hv.sobolev_two hΩ hd w
  rw [eLpNorm_norm _ hg.aestronglyMeasurable] at hSob
  have htop := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := CGns d 2)) hg.eLpNorm_ne_top
  have hv_memLp_q : MemLp v q μ := hSob.trans_lt (lt_top_iff_ne_top.mpr htop)
  have hreal := ENNReal.toReal_mono htop hSob
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (C_gns_nonneg d 2),
    MeasureTheory.toReal_eLpNorm] at hreal
  have hq_ne_zero : q ≠ 0 := by
    dsimp [q]; rw [ENNReal.ofReal_eq_zero]; linarith
  have hv_lp_eq :
      MeasureTheory.lpNorm v q μ =
        (∫ x in Ω, |v x| ^ qexp ∂volume) ^ (1 / qexp) := by
    rw [MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal (μ := μ) (f := v)]
    · simp [μ, q, qexp, ENNReal.toReal_ofReal hq_pos.le, Real.norm_eq_abs]
    · exact hq_ne_zero
    · exact ENNReal.ofReal_ne_top
    · exact hv_memLp_q.aestronglyMeasurable
  have hv_int : IntegrableOn (fun x => |v x| ^ qexp) Ω volume := by
    change Integrable (fun x => |v x| ^ qexp) (volume.restrict Ω)
    simpa [μ, q, qexp, ENNReal.toReal_ofReal hq_pos.le, Real.norm_eq_abs] using
      hv_memLp_q.integrable_norm_rpow hq_ne_zero ENNReal.ofReal_ne_top
  have hpow : Set.EqOn (fun x => |v x| ^ qexp) (fun x => |f x| ^ (moserChi d * p)) B := by
    intro x hx
    dsimp
    rw [he x hx, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg _), hq]
    ring_nf
  refine ⟨(hv_int.mono_set hsub).congr_fun hpow hB, ?_⟩
  rw [← setIntegral_congr_fun hB hpow]
  calc
    _ ≤ (∫ x in Ω, |v x| ^ qexp) ^ (1 / moserChi d) :=
      Real.rpow_le_rpow (integral_nonneg fun x => by positivity)
        (setIntegral_mono_set hv_int (ae_of_all _ fun x => by positivity) (ae_of_all _ hsub))
        (by positivity)
    _ = (MeasureTheory.lpNorm v q μ) ^ 2 := by
      rw [hv_lp_eq, ← Real.rpow_mul_natCast (by exact integral_nonneg fun x => by positivity)]
      congr 1
      rw [hq]
      push_cast
      ring
    _ ≤ _ := by
      rw [hg.integral_norm_sq_eq_eLpNorm_toReal_sq, ← mul_pow]
      exact pow_le_pow_left₀ MeasureTheory.lpNorm_nonneg hreal _

/-- Turn a family of localized energy estimates into one reverse Hölder step.
The factor D can be taken to be twice the square of the Sobolev constant.
The same implication works for a positive part, a supersolution or its reciprocal. -/
theorem reverseHolder_of_cutoff_energy
    {z : E} {f : E → ℝ} {p r s K D : ℝ}
    (hd : 2 < (d : ℝ)) (hp : 0 < p) (hr : 0 < r) (hrs : r < s)
    (hD : 2 * (CGns d 2) ^ 2 ≤ D) (hK : 0 ≤ K)
    (h : ∀ η : E → ℝ, ∀ C : ℝ, ContDiff ℝ (⊤ : ℕ∞) η → (∀ x, 0 ≤ η x) →
      (∀ x, |η x| ≤ 1) → (∀ x, ‖fderiv ℝ η x‖ ≤ C) → tsupport η ⊆ Metric.ball z s →
      ∃ w : MemW1pWitness 2 (fun x => η x * |f x| ^ (p / 2)) (Metric.ball z s),
        MemW01p 2 (fun x => η x * |f x| ^ (p / 2)) (Metric.ball z s) ∧
        ∫ x in Metric.ball z s, ‖w.weakGrad x‖ ^ 2 ≤
          2 * C ^ 2 * K * ∫ x in Metric.ball z s, |f x| ^ p) :
    IntegrableOn (fun x => |f x| ^ (moserChi d * p)) (Metric.ball z r) ∧
      (∫ x in Metric.ball z r, |f x| ^ (moserChi d * p)) ^ (1 / (moserChi d * p)) ≤
        ((D / (s - r) ^ 2) * K) ^ (1 / p) *
          (∫ x in Metric.ball z s, |f x| ^ p) ^ (1 / p) := by
  let I := ∫ x in Metric.ball z s, |f x| ^ p
  let J := ∫ x in Metric.ball z r, |f x| ^ (moserChi d * p)
  have hI : 0 ≤ I := integral_nonneg fun _ => by positivity
  have hJ : 0 ≤ J := integral_nonneg fun _ => by positivity
  have hD' : 0 ≤ D := le_trans (by positivity) hD
  let g := fun C : ℝ => D * C ^ 2 * K * I
  have hstep : IntegrableOn (fun x => |f x| ^ (moserChi d * p)) (Metric.ball z r) ∧
      J ^ (1 / moserChi d) ≤ g (s - r)⁻¹ := by
    refine SmoothCutoff.and_le_of_forall_contDiff_on_concentric_balls z hr hrs
      (by unfold g; fun_prop) ?_
    intro η C hs hn h1 hb _ hdη ht
    obtain ⟨w, hw, hwg⟩ := h η C hs hn hb hdη ht
    obtain ⟨hi, hle⟩ := hw.moser_integral_le hd Metric.isOpen_ball measurableSet_ball
      (Metric.ball_subset_ball hrs.le) (p := p) (f := f) w
      (fun x hx => by rw [h1 x hx, one_mul])
    refine ⟨hi, hle.trans ((mul_le_mul_of_nonneg_left hwg (sq_nonneg _)).trans ?_)⟩
    change _ * (2 * C ^ 2 * K * I) ≤ D * C ^ 2 * K * I
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_comm _ (2 : ℝ)]
    gcongr
  refine ⟨hstep.1, ?_⟩
  change J ^ _ ≤ _ * I ^ _
  rw [show 1 / (moserChi d * p) = (1 / moserChi d) * (1 / p) by ring,
    Real.rpow_mul hJ, ← Real.mul_rpow (by positivity) hI]
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  simpa only [g, inv_pow, div_eq_mul_inv] using hstep.2

theorem moser_energy_anchor_le : 2 * (CGns d 2) ^ 2 ≤ CMoserAnchor d := by
  refine le_trans ?_ (cutoff_sobolev_anchor_le_C_MoserAnchor (d := d))
  gcongr
  norm_num [Mst]

end DeGiorgi
