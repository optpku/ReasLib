/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Energy.GalerkinLadder
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Galerkin.FatouMass

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral hiding TensorEigenIdx
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Parabolic (zero_mem_lowerState)
open DifferentialGeometry.Analysis.Spectral
  (cc_partial_le_norm smoothCcTensorBilinForm_ccTensor02Symm_symm eigenIdxFinset galerkinEnergy
    galerkin_energy_uniform_bound_perScale ccTensorToHs)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

theorem galerkin_action_all_order_tame_bound (g₀ g_bg : SmoothRiemannianMetric I M)
    {κ R δ R5 : ℝ} (hhm : HasDeTurckRemainderAllOrderLadderBound (I := I) (M := M) g₀ g_bg κ)
    (hR : 0 ≤ R) (hδ : δ < 1) (hδ0 : 0 ≤ δ) (hδ3 : δ ≤ 1 / 3)
    (hreal : ∀ T : SmoothCcTensor g₀ 0 2,
      ‖ccTensorToHs (I := I) (M := M) g₀ 2
        (((1 : ℕ) : ℝ) + 1) T‖ ≤ R →
        gFibreOpBound (I := I) (M := M) g₀
          (ccTensorBilinSymm (I := I) g₀ T) δ)
    (m : ℕ) :
    ∃ Kmid : ℝ, 0 ≤ Kmid ∧
      ∀ (F : Finset (TensorEigenIdx (I := I) (M := M) g₀ 0 2))
        (c : TensorEigenIdx (I := I) (M := M) g₀ 0 2 → ℝ),
        Real.sqrt (∑ i ∈ F,
          tensorSobolevWeight (I := I) (M := M) i 5 * (c i) ^ 2) ≤ R5 →
        Real.sqrt (∑ i ∈ F,
          tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
            ((galerkinActionVector (I := I) (M := M) g₀ g_bg hR hδ hreal F c).coeff i) ^ 2) ≤
          κ * (δ / (1 - δ) ^ 2) *
              Real.sqrt (∑ i ∈ F,
                tensorSobolevWeight (I := I) (M := M) i ((m : ℝ) + 2) *
                  (c i) ^ 2) +
            Kmid * Real.sqrt (∑ i ∈ F,
              tensorSobolevWeight (I := I) (M := M) i ((m : ℝ) + 1) *
                (c i) ^ 2) := by
  classical
  obtain ⟨Clower, hClower, hladder⟩ := hhm.2 hδ0 hδ3
  refine ⟨Clower R5 m, hClower R5 m, ?_⟩
  intro F c hE5
  let T : SmoothCcTensor g₀ 0 2 :=
    ccTensor02Symm (I := I) (M := M) g₀
      (galerkinCoreRep (I := I) (M := M) g₀ R F c)
  have hsym : ∀ (x : M) (u v : TangentSpace I x),
      ccTensorBilin (I := I) g₀ T x u v =
        ccTensorBilin (I := I) g₀ T x v u := by
    dsimp only [T]
    exact smoothCcTensorBilinForm_ccTensor02Symm_symm
      (I := I) (M := M) g₀ _
  have hδg : gFibreOpBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ T) δ := by
    dsimp only [T]
    exact galerkinRepFib (I := I) (M := M) g₀ hR hreal F c
  have hδZ : gFibreOpBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ (0 : SmoothCcTensor g₀ 0 2)) δ :=
    zeroMetricPerturbation_fibre_bound (I := I) (M := M) g₀ hR hreal
  have hT5 :
      ‖ccTensorToHs (I := I) (M := M) g₀ 2 5 T‖ ≤ R5 := by
    dsimp only [T]
    exact (galerkinRepHs_le (I := I) (M := M) g₀ 5 hR F c).trans hE5
  have hb := hladder T hsym hδg hδZ hT5 m
  obtain ⟨_, _, hsplit⟩ := lowData_split (I := I) (M := M) g₀ g_bg
  rw [(hsplit T hsym hδ3 hδ0 hδg hδZ).1] at hb
  have htop := galerkinRepHs_le (I := I) (M := M) g₀ ((m : ℝ) + 2) hR F c
  have hmid := galerkinRepHs_le (I := I) (M := M) g₀ ((m : ℝ) + 1) hR F c
  have hrate : 0 ≤ δ / (1 - δ) ^ 2 := div_nonneg hδ0 (sq_nonneg _)
  have hα : 0 ≤ κ * (δ / (1 - δ) ^ 2) := mul_nonneg hhm.1 hrate
  have hb' := hb.trans (add_le_add
    (mul_le_mul_of_nonneg_left htop hα)
    (mul_le_mul_of_nonneg_left hmid (hClower R5 m)))
  let W : SmoothCcTensor g₀ 0 2 :=
    (lowerScaleActionCoefficients (I := I) (M := M) g₀ g_bg T hδ hδg hδZ).secondOrderAction
        (I := I) (M := M) T +
      (lowerScaleActionCoefficients (I := I) (M := M) g₀ g_bg T hδ hδg hδZ).firstOrderAction
        (I := I) (M := M) T
  have hmass := cc_partial_le_norm (I := I) (M := M) g₀ 2 (m : ℝ) W F
  have hcc :
      _root_.DifferentialGeometry.Analysis.Spectral.ccTensorToHs
          (I := I) (M := M) g₀ 2 (m : ℝ) W =
        ccTensorToHs (I := I) (M := M) g₀ 2 (m : ℝ) W := by
    refine TensorHs.ext ?_
    funext i
    simp only [_root_.DifferentialGeometry.Analysis.Spectral.ccTensorToHs_coeff,
      _root_.DifferentialGeometry.Analysis.Spectral.ccTensorToHs_coeff]
  rw [hcc] at hmass
  have hmassSmooth :
      ∑ i ∈ F, tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
          ((ccTensorToHs (I := I) (M := M) g₀ 2 (m : ℝ) W).coeff i) ^ 2 ≤
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 (m : ℝ) W‖ ^ 2 := by
    simpa only [_root_.DifferentialGeometry.Analysis.Spectral.ccTensorToHs_coeff]
      using hmass
  have hgal :
      galerkinActionVector (I := I) (M := M) g₀ g_bg
          hR hδ hreal F c =
        ccTensorToHs (I := I) (M := M) g₀ 2 ((1 : ℕ) : ℝ) W := by
    unfold galerkinActionVector
    dsimp only [T, W]
  have hcoeff : ∀ i,
      (galerkinActionVector (I := I) (M := M) g₀ g_bg
          hR hδ hreal F c).coeff i =
        (ccTensorToHs (I := I) (M := M) g₀ 2 (m : ℝ) W).coeff i := by
    intro i
    rw [hgal]
    simp only [_root_.DifferentialGeometry.Analysis.Spectral.ccTensorToHs_coeff]
  have hmass' :
      ∑ i ∈ F, tensorSobolevWeight (I := I) (M := M) i (m : ℝ) *
          ((galerkinActionVector (I := I) (M := M) g₀ g_bg
            hR hδ hreal F c).coeff i) ^ 2 ≤
        ‖ccTensorToHs (I := I) (M := M) g₀ 2 (m : ℝ) W‖ ^ 2 := by
    simpa only [hcoeff] using hmassSmooth
  have hsqrtMass := Real.sqrt_le_sqrt hmass'
  have hsqrtNorm := Real.sqrt_sq (norm_nonneg
    (ccTensorToHs (I := I) (M := M) g₀ 2 (m : ℝ) W))
  have hbW :
      ‖ccTensorToHs (I := I) (M := M) g₀ 2 (m : ℝ) W‖ ≤
        κ * (δ / (1 - δ) ^ 2) *
            Real.sqrt (∑ i ∈ F,
              tensorSobolevWeight (I := I) (M := M) i ((m : ℝ) + 2) * (c i) ^ 2) +
          Clower R5 m * Real.sqrt (∑ i ∈ F,
            tensorSobolevWeight (I := I) (M := M) i ((m : ℝ) + 1) * (c i) ^ 2) := by
    simpa only [W] using hb'
  exact (hsqrtMass.trans_eq hsqrtNorm).trans hbW

/-- The H⁵ bound controls the nonlinear term uniformly while the Sobolev
order increases. The projected evolution only enters through the energy path. -/
theorem GalerkinApproximation.energy_above_five
    {g₀ g_bg : SmoothRiemannianMetric I M} {δ Ctop B1 ρ P T : ℝ}
    {fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T}
    {fseq : ℕ → timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T}
    (h : GalerkinApproximation (I := I) (M := M) g₀ g_bg δ Ctop B1 ρ P fLo fseq)
    {κ ε : ℝ}
    (hhm : HasDeTurckRemainderAllOrderLadderBound (I := I) (M := M) g₀ g_bg κ)
    (hε : 0 < ε) (habs : κ * (δ / (1 - δ) ^ 2) + ε < 1) :
    ∀ k : ℕ, GalerkinEnergyBound (I := I) (M := M) g₀ fseq (6 + (k : ℝ)) := by
  classical
  have hsol := h.path
  obtain ⟨R5, _, hE5cap⟩ := h.energy_five.sqrt_bound
  have hRpos := lowRegularityStateRadius_pos hsol.top_nonneg hsol.slope_nonneg
    hsol.outer_pos hsol.realize_pos
  have hmassPack := fun k : ℕ =>
    galerkin_action_all_order_tame_bound (I := I) (M := M) g₀ g_bg (R5 := R5)
      hhm hRpos.le hsol.threshold_lt_one hsol.threshold_nonneg hsol.threshold_le_third
      (lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1)
        (ρ := ρ) hsol.realize_pos.le hsol.metric_realization) (5 + k)
  choose Kmid _ hmass using hmassPack
  obtain ⟨Cseed, hCseed, hseed⟩ := exists_zero_state_deTurck_remainder_spectral_bound (I := I) (M := M) g₀ g_bg
    hRpos hsol.threshold_lt_one
    (lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1)
      (ρ := ρ) hsol.realize_pos.le hsol.metric_realization) hsol.smoothCore_continuous
  let α : ℝ := κ * (δ / (1 - δ) ^ 2)
  have hclosure : ∀ (N : ℕ) (k : ℕ), ∀ t ∈ Set.Ico (0 : ℝ) T,
      2 * ∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
          tensorSobolevWeight (I := I) (M := M) i (6 + (k : ℝ)) *
            (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t i *
              galerkinTameForce (I := I) (M := M) g₀ 1 hRpos.le
                (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hsol.threshold_lt_one hsol.top_nonneg hsol.slope_nonneg
                  hsol.outer_pos hsol.realize_pos hsol.metric_realization)
                (eigenIdxFinset (I := I) (M := M) g₀ N)
                (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t) i) ≤
        (2 * α + ε) * galerkinEnergy (I := I) (M := M)
            (eigenIdxFinset (I := I) (M := M) g₀ N)
            (galerkinSolutionMode (I := I) (M := M) g₀ fseq N)
            (6 + (k : ℝ) + 1) t +
          (Kmid k ^ 2 / ε) * galerkinEnergy (I := I) (M := M)
            (eigenIdxFinset (I := I) (M := M) g₀ N)
            (galerkinSolutionMode (I := I) (M := M) g₀ fseq N)
            (6 + (k : ℝ)) t +
          2 * Cseed (6 + k) *
            Real.sqrt (galerkinEnergy (I := I) (M := M)
              (eigenIdxFinset (I := I) (M := M) g₀ N)
              (galerkinSolutionMode (I := I) (M := M) g₀ fseq N)
              (6 + (k : ℝ)) t) := by
    intro N k t ht
    have hsplit : ∀ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
        galerkinTameForce (I := I) (M := M) g₀ 1 hRpos.le
            (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hsol.threshold_lt_one hsol.top_nonneg hsol.slope_nonneg
              hsol.outer_pos hsol.realize_pos hsol.metric_realization)
            (eigenIdxFinset (I := I) (M := M) g₀ N)
            (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t) i =
          (galerkinActionVector (I := I) (M := M) g₀ g_bg hRpos.le hsol.threshold_lt_one
            (lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1)
              (ρ := ρ) hsol.realize_pos.le hsol.metric_realization)
            (eigenIdxFinset (I := I) (M := M) g₀ N)
            (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t)).coeff i +
          (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hsol.threshold_lt_one hsol.top_nonneg hsol.slope_nonneg
            hsol.outer_pos hsol.realize_pos hsol.metric_realization
            ⟨0, zero_mem_lowerState (I := I) (M := M) g₀ 1 hRpos.le⟩).coeff i := by
      intro i hi
      rw [galerkinForceTerm (I := I) (M := M) g₀ g_bg hsol.threshold_lt_one hsol.threshold_nonneg hsol.threshold_le_third
        hsol.top_nonneg hsol.slope_nonneg hsol.outer_pos hsol.realize_pos hsol.metric_realization hsol.smoothCore_continuous
        (eigenIdxFinset (I := I) (M := M) g₀ N)
        (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t) i, ite_eq_left hi]

    have hstatRaw := hseed (6 + k) (eigenIdxFinset (I := I) (M := M) g₀ N)
    have hstat : ∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
        tensorSobolevWeight (I := I) (M := M) i (6 + (k : ℝ)) *
          ((boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hsol.threshold_lt_one hsol.top_nonneg hsol.slope_nonneg
            hsol.outer_pos hsol.realize_pos hsol.metric_realization
            ⟨0, zero_mem_lowerState (I := I) (M := M) g₀ 1 hRpos.le⟩).coeff i) ^ 2 ≤
          Cseed (6 + k) ^ 2 := by
      simpa only [boundedDeTurckRemainderOnLowerState, Nat.cast_add,
        Nat.cast_ofNat] using hstatRaw
    have hladder :
        Real.sqrt (∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
          tensorSobolevWeight (I := I) (M := M) i ((6 + (k : ℝ)) - 1) *
            ((galerkinActionVector (I := I) (M := M) g₀ g_bg hRpos.le hsol.threshold_lt_one
              (lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1)
                (ρ := ρ) hsol.realize_pos.le hsol.metric_realization)
              (eigenIdxFinset (I := I) (M := M) g₀ N)
              (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t)).coeff i) ^ 2) ≤
            α * Real.sqrt (∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
              tensorSobolevWeight (I := I) (M := M) i ((6 + (k : ℝ)) + 1) *
                (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t i) ^ 2) +
              Kmid k * Real.sqrt (∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
                tensorSobolevWeight (I := I) (M := M) i (6 + (k : ℝ)) *
                  (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t i) ^ 2) := by
      have hm := hmass k (eigenIdxFinset (I := I) (M := M) g₀ N)
        (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t)
        (hE5cap N t (Set.Ico_subset_Icc_self ht))
      dsimp only [α]
      rw [show (6 + (k : ℝ)) - 1 = (((5 + k : ℕ) : ℝ)) by push_cast; ring,
        show (6 + (k : ℝ)) + 1 = (((5 + k : ℕ) : ℝ)) + 2 by push_cast; ring,
        show (6 + (k : ℝ)) = (((5 + k : ℕ) : ℝ)) + 1 by push_cast; ring]
      exact hm
    have hres := two_mul_sum_ladder_le (I := I) (M := M)
      (eigenIdxFinset (I := I) (M := M) g₀ N) (6 + (k : ℝ))
      (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t)
      (fun i => (galerkinActionVector (I := I) (M := M) g₀ g_bg hRpos.le hsol.threshold_lt_one
        (lowRegularityMetricRealization (I := I) (M := M) g₀ (Ctop := Ctop) (B1 := B1)
          (ρ := ρ) hsol.realize_pos.le hsol.metric_realization)
        (eigenIdxFinset (I := I) (M := M) g₀ N)
        (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t)).coeff i)
      (fun i => (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hsol.threshold_lt_one hsol.top_nonneg hsol.slope_nonneg
        hsol.outer_pos hsol.realize_pos hsol.metric_realization
        ⟨0, zero_mem_lowerState (I := I) (M := M) g₀ 1 hRpos.le⟩).coeff i)
      (galerkinTameForce (I := I) (M := M) g₀ 1 hRpos.le
        (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hsol.threshold_lt_one hsol.top_nonneg hsol.slope_nonneg
          hsol.outer_pos hsol.realize_pos hsol.metric_realization)
        (eigenIdxFinset (I := I) (M := M) g₀ N)
        (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t))
      (hCseed (6 + k)) hε hsplit hladder hstat
    unfold galerkinEnergy
    exact hres
  refine galerkin_energy_uniform_bound_perScale (I := I) (M := M)
    (g := g₀) (r := 0) (s₀ := 2)
    (U := galerkinSolutionMode (I := I) (M := M) g₀ fseq)
    (Fseq := fun N t => galerkinTameForce (I := I) (M := M) g₀ 1 hRpos.le
      (boundedDeTurckRemainderOnLowerState (I := I) (M := M) g₀ g_bg hsol.threshold_lt_one hsol.top_nonneg hsol.slope_nonneg
        hsol.outer_pos hsol.realize_pos hsol.metric_realization)
      (eigenIdxFinset (I := I) (M := M) g₀ N)
      (galerkinSolutionMode (I := I) (M := M) g₀ fseq N t))
    (sseq := fun N => eigenIdxFinset (I := I) (M := M) g₀ N)
    (T := T) (σ₀ := 6) (Cδ := 2 * α + ε)
    (Cmid := fun k => Kmid k ^ 2 / ε)
    (seed := fun k => 2 * Cseed (6 + k)) (B0 := fun _ => 0)
    (by dsimp only [α] at habs ⊢; nlinarith)
    (fun k => div_nonneg (sq_nonneg _) hε.le)
    hsol.continuous hsol.derivative hclosure ?_
  intro N k
  unfold galerkinEnergy
  have hz : ∑ i ∈ eigenIdxFinset (I := I) (M := M) g₀ N,
      tensorSobolevWeight (I := I) (M := M) i (6 + (k : ℝ)) *
        galerkinSolutionMode (I := I) (M := M) g₀ fseq N 0 i ^ 2 = 0 := by
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [hsol.initial N i]
    ring
  rw [hz]

def HasUniformGalerkinEnergyBounds (g₀ : SmoothRiemannianMetric I M) {T : ℝ}
    (fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (fseq : ℕ → timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T) :
    Prop :=
  (∀ (i : TensorEigenIdx (I := I) (M := M) g₀ 0 2), ∀ t ∈ Set.Icc (0 : ℝ) T,
      Tendsto (fun N => galerkinSolutionMode (I := I) (M := M) g₀ fseq N t i) atTop
        (𝓝 (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
          (fun u => (timeModeCoeff (I := I) (M := M) fLo i) u) t))) ∧
    ∀ k : ℕ, GalerkinEnergyBound (I := I) (M := M) g₀ fseq (5 + (k : ℝ))

theorem GalerkinApproximation.uniform_energy_bounds
    {g₀ g_bg : SmoothRiemannianMetric I M} {δ Ctop B1 ρ P T : ℝ}
    {fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T}
    {fseq : ℕ → timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T}
    (h : GalerkinApproximation (I := I) (M := M) g₀ g_bg δ Ctop B1 ρ P fLo fseq) :
    HasUniformGalerkinEnergyBounds (I := I) (M := M) g₀ fLo fseq := by
  have hsol := h.path
  obtain ⟨A, B, ε, hgate, hε, hbudget⟩ := h.absorption
  obtain ⟨κ, hhm, hκA⟩ := hgate.2.2.2.2.2
  have hrate : 0 ≤ δ / (1 - δ) ^ 2 :=
    div_nonneg hsol.threshold_nonneg (sq_nonneg _)
  have hstate : 0 ≤ lowRegularityStateRadius Ctop B1 ρ P :=
    (lowRegularityStateRadius_pos hsol.top_nonneg hsol.slope_nonneg hsol.outer_pos hsol.realize_pos).le
  have hκrate : κ * (δ / (1 - δ) ^ 2) ≤
      A * (δ / (1 - δ) ^ 2) :=
    mul_le_mul_of_nonneg_right hκA hrate
  have hBstate : 0 ≤ B * lowRegularityStateRadius Ctop B1 ρ P :=
    mul_nonneg hgate.2.1 hstate
  have habs : κ * (δ / (1 - δ) ^ 2) + ε < 1 := by
    linarith only [hκrate, hBstate, hbudget]
  refine ⟨h.tendsto, ?_⟩
  intro k
  cases k with
  | zero => simpa only [Nat.cast_zero, add_zero] using h.energy_five
  | succ k =>
      rw [show (5 : ℝ) + ((Nat.succ k : ℕ) : ℝ) = 6 + (k : ℝ) by push_cast; ring]
      exact h.energy_above_five hhm hε habs k

omit [BoundarylessManifold I M] in
theorem HasUniformGalerkinEnergyBounds.limit
    {g₀ : SmoothRiemannianMetric I M} {T : ℝ}
    {fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T}
    {fseq : ℕ → timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T}
    (hpath : HasUniformGalerkinEnergyBounds (I := I) (M := M) g₀ fLo fseq) :
    ∀ σ : ℝ, ∃ Cσ : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      Summable (fun i => tensorSobolevWeight (I := I) (M := M) i σ *
          (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
            (fun u => (timeModeCoeff (I := I) (M := M) fLo i) u) t) ^ 2) ∧
        ∑' i, tensorSobolevWeight (I := I) (M := M) i σ *
            (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
              (fun u => (timeModeCoeff (I := I) (M := M) fLo i) u) t) ^ 2 ≤
          Cσ := by
  intro σ
  obtain ⟨k, hk⟩ := exists_nat_ge (σ - 5)
  have hστ : σ ≤ 5 + (k : ℝ) := by linarith
  obtain ⟨Φ, hΦ⟩ := hpath.2 k
  refine ⟨Φ, ?_⟩
  exact weightedEnergyLimit_bound (I := I) (M := M) g₀ fLo fseq hpath.1 hστ hΦ

theorem exists_galerkin_approximation_with_uniform_all_order_energy_bounds
    (g₀ : SmoothRiemannianMetric I M)
    {δ Ctop B0 B1 D ρ P Rcap Ctop₂ Kr2 Kr1 Kcap T : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1)
    (fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hlo : IsAdaptedLowRegularitySolution (I := I) (M := M) (δ := δ) (Ctop := Ctop)
      (B0 := B0) (B1 := B1) (D := D) (ρ := ρ) (P := P)
      g₀ hT hT1 fLo Rcap Ctop₂ Kr2 Kr1 Kcap) :
    ∃ (fseq : ℕ → timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T),
      HasUniformGalerkinEnergyBounds (I := I) (M := M) g₀ fLo fseq := by
  obtain ⟨fseq, hpath⟩ := exists_galerkin_approximation (I := I) (M := M)
    g₀ hT hT1 fLo hlo
  exact ⟨fseq, hpath.uniform_energy_bounds⟩

theorem per_mode_limit_weighted_energy_bound_all_orders
    (g₀ : SmoothRiemannianMetric I M)
    {δ Ctop B0 B1 D ρ P Rcap Ctop₂ Kr2 Kr1 Kcap T : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1)
    (fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hlo : IsAdaptedLowRegularitySolution (I := I) (M := M) (δ := δ) (Ctop := Ctop)
      (B0 := B0) (B1 := B1) (D := D) (ρ := ρ) (P := P)
      g₀ hT hT1 fLo Rcap Ctop₂ Kr2 Kr1 Kcap) :
    ∀ σ : ℝ, ∃ Cσ : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      Summable (fun i => tensorSobolevWeight (I := I) (M := M) i σ *
          (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
            (fun u => (timeModeCoeff (I := I) (M := M) fLo i) u) t) ^ 2) ∧
        ∑' i, tensorSobolevWeight (I := I) (M := M) i σ *
            (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
              (fun u => (timeModeCoeff (I := I) (M := M) fLo i) u) t) ^ 2 ≤
          Cσ := by
  classical
  obtain ⟨fseq, hpath⟩ := exists_galerkin_approximation_with_uniform_all_order_energy_bounds (I := I) (M := M)
    g₀ hT hT1 fLo hlo
  exact hpath.limit

theorem exists_galerkin_approximation_with_uniform_all_order_energy_bounds_background
    (g₀ g_bg : SmoothRiemannianMetric I M) (K : LowRegularityBoundParameters)
    {Rcap Ctop₂ Kr2 Kr1 Kcap T : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1)
    (u : MaximalRegularitySolutionSpace (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
      ((1 : ℕ) : ℝ) T)
    (gforce : timeL2
      (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hlo : IsAdaptedBackgroundLowRegularitySolution (I := I) (M := M) g₀ g_bg K hT hT1
      u gforce Rcap Ctop₂ Kr2 Kr1 Kcap) :
    ∃ (fseq : ℕ → timeL2
        (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T),
      HasUniformGalerkinEnergyBounds (I := I) (M := M) g₀ gforce fseq := by
  obtain ⟨fseq, hpath⟩ := exists_galerkin_approximation_background (I := I) (M := M)
    g₀ g_bg K hT hT1 u gforce hlo
  exact ⟨fseq, hpath.uniform_energy_bounds⟩

theorem per_mode_limit_weighted_energy_bound_all_orders_background
    (g₀ g_bg : SmoothRiemannianMetric I M) (K : LowRegularityBoundParameters)
    {Rcap Ctop₂ Kr2 Kr1 Kcap T : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1)
    (u : MaximalRegularitySolutionSpace (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
      ((1 : ℕ) : ℝ) T)
    (gforce : timeL2
      (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hlo : IsAdaptedBackgroundLowRegularitySolution (I := I) (M := M) g₀ g_bg K hT hT1
      u gforce Rcap Ctop₂ Kr2 Kr1 Kcap) :
    ∀ σ : ℝ, ∃ Cσ : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      Summable (fun i => tensorSobolevWeight (I := I) (M := M) i σ *
          (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
            (fun s => (timeModeCoeff (I := I) (M := M) gforce i) s) t) ^ 2) ∧
        ∑' i, tensorSobolevWeight (I := I) (M := M) i σ *
            (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
              (fun s => (timeModeCoeff (I := I) (M := M) gforce i) s) t) ^ 2 ≤
          Cσ := by
  classical
  obtain ⟨fseq, hpath⟩ := exists_galerkin_approximation_with_uniform_all_order_energy_bounds_background (I := I) (M := M)
    g₀ g_bg K hT hT1 u gforce hlo
  exact hpath.limit

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral
