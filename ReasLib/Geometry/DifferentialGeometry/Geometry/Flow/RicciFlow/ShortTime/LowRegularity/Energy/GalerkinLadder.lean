/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Galerkin.FatouMass
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Background.Solution.Adapted
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Background.Forcing.GalerkinSequence

/-!
# Energy estimates along Galerkin approximations

The forcing sequence can come from either construction of an adapted
solution. After the projected equations have been checked, the same third
order bound and absorption inequality imply the fourth and fifth order
bounds. Only the construction of the sequence uses the original solution.
-/

noncomputable section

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
open DifferentialGeometry.Analysis.Spectral
  (eigenIdxFinset fatou_sq_mass galerkinEnergy tendsto_eigenIdxFinset_atTop)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [BoundarylessManifold I M] in
/-- Uniform energy controls the square root entering the next Sobolev estimate. -/
theorem GalerkinEnergyBound.sqrt_bound
    {g₀ : SmoothRiemannianMetric I M} {T σ : ℝ}
    {fseq : ℕ → timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T}
    (h : GalerkinEnergyBound (I := I) (M := M) g₀ fseq σ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      Real.sqrt (galerkinEnergy (I := I) (M := M)
        (eigenIdxFinset (I := I) (M := M) g₀ N)
        (galerkinSolutionMode (I := I) (M := M) g₀ fseq N) σ t) ≤ R := by
  obtain ⟨Φ, hΦ⟩ := h
  exact ⟨Real.sqrt Φ, Real.sqrt_nonneg _, fun N t ht => Real.sqrt_le_sqrt (hΦ N t ht)⟩

/-- A sequence approaching the prescribed solution mode by mode, with enough
energy control to run the estimates at all higher orders. -/
structure GalerkinApproximation (g₀ g_bg : SmoothRiemannianMetric I M)
    (δ Ctop B1 ρ P : ℝ) {T : ℝ}
    (fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (fseq : ℕ → timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T) : Prop where
  tendsto : ∀ (i : TensorEigenIdx (I := I) (M := M) g₀ 0 2), ∀ t ∈ Set.Icc (0 : ℝ) T,
    Tendsto (fun N => galerkinSolutionMode (I := I) (M := M) g₀ fseq N t i) atTop
      (𝓝 (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
        (fun u => (timeModeCoeff (I := I) (M := M) fLo i) u) t))
  path : GalerkinEnergyPath (I := I) (M := M) g₀ g_bg δ Ctop B1 ρ P fseq
  absorption : ∃ A B ε : ℝ, HasEnergyLadderAbsorptionConstants (I := I) (M := M)
    g₀ g_bg A B ∧ 0 < ε ∧
      A * (δ / (1 - δ) ^ 2) + B * lowRegularityStateRadius Ctop B1 ρ P + ε < 1

theorem GalerkinApproximation.energy_five
    {g₀ g_bg : SmoothRiemannianMetric I M} {δ Ctop B1 ρ P T : ℝ}
    {fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T}
    {fseq : ℕ → timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T}
    (h : GalerkinApproximation (I := I) (M := M) g₀ g_bg δ Ctop B1 ρ P fLo fseq) :
    GalerkinEnergyBound (I := I) (M := M) g₀ fseq 5 := by
  obtain ⟨A, B, ε, hgate, hε, hbudget⟩ := h.absorption
  have hsol := h.path
  obtain ⟨R3, hR3, hE3⟩ := hsol.energy_three.sqrt_bound
  have hstate := (lowRegularityStateRadius_pos hsol.top_nonneg hsol.slope_nonneg
    hsol.outer_pos hsol.realize_pos).le
  have absorb {C K r s : ℝ} (hA : C * K ≤ A) (hB : r + s ≤ B) :
      C * (K * (δ / (1 - δ) ^ 2)) + r * lowRegularityStateRadius Ctop B1 ρ P +
        s * lowRegularityStateRadius Ctop B1 ρ P + ε < 1 :=
    (add_le_add_left (energyLadder_absorption_coefficient_le hA hB hsol.threshold_nonneg hstate)
      ε).trans_lt hbudget
  obtain ⟨C3, Kr24, Kr14, K3, hord4, hA4, hB4⟩ := hgate.2.2.2.1
  have h4 : GalerkinEnergyBound (I := I) (M := M) g₀ fseq 4 :=
    hord4.2.2.2.2 (δ := δ) (Ctop := Ctop) (B1 := B1) (ρ := ρ) (P := P) (T := T)
      (R3 := R3) hsol.threshold_lt_one hsol.threshold_nonneg hsol.threshold_le_third
      hsol.top_nonneg hsol.slope_nonneg hsol.outer_pos hsol.realize_pos
      hsol.metric_realization hsol.smoothCore_continuous hsol.continuous hsol.derivative
      hsol.initial hR3 hE3 hε (absorb hA4 hB4)
  obtain ⟨R4, hR4, hE4⟩ := h4.sqrt_bound
  obtain ⟨C4, Kr25, Kr15, K4, hord5, hA5, hB5⟩ := hgate.2.2.2.2.1
  exact hord5.2.2.2.2 (δ := δ) (Ctop := Ctop) (B1 := B1) (ρ := ρ) (P := P) (T := T)
    (R3 := R3) (R4 := R4) hsol.threshold_lt_one hsol.threshold_nonneg hsol.threshold_le_third
    hsol.top_nonneg hsol.slope_nonneg hsol.outer_pos hsol.realize_pos
    hsol.metric_realization hsol.smoothCore_continuous hsol.continuous hsol.derivative
    hsol.initial hR3 hE3 hR4 hE4 hε (absorb hA5 hB5)

theorem exists_galerkin_approximation
    (g₀ : SmoothRiemannianMetric I M)
    {δ Ctop B0 B1 D ρ P Rcap Ctop₂ Kr2 Kr1 Kcap T : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1)
    (fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hlo : IsAdaptedLowRegularitySolution (I := I) (M := M) (δ := δ) (Ctop := Ctop)
      (B0 := B0) (B1 := B1) (D := D) (ρ := ρ) (P := P)
      g₀ hT hT1 fLo Rcap Ctop₂ Kr2 Kr1 Kcap) :
    ∃ (fseq : ℕ → timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T),
      GalerkinApproximation (I := I) (M := M) g₀ g₀ δ Ctop B1 ρ P fLo fseq := by
  classical
  have hsol := hlo.toIsLowRegularitySolutionAt
  obtain ⟨fseq, _hconv, hmode, hpack⟩ :=
    exists_galerkin_projected_forcing_sequence_with_mode_convergence (I := I) (M := M) g₀ hT hT1 fLo hsol
  obtain ⟨A, B, hgate, hA3, hB3, ε, hε, hbudget⟩ := hlo.exists_absorption_constants_and_margin
  have hstate : 0 ≤ lowRegularityStateRadius Ctop B1 ρ P :=
    (lowRegularityStateRadius_pos hsol.top_nonneg hsol.slope_nonneg hsol.outer_pos hsol.realize_pos).le
  have hdom3 := energyLadder_absorption_coefficient_le hA3 hB3 hsol.threshold_nonneg hstate
  have habs3 :
      Ctop₂ * (Kcap * (δ / (1 - δ) ^ 2)) +
          Kr2 * lowRegularityStateRadius Ctop B1 ρ P +
          Kr1 * lowRegularityStateRadius Ctop B1 ρ P + ε < 1 := by
    linarith only [hdom3, hbudget]
  have hL2H3 (N : ℕ) := galerkin_energy_three_integral_bound (I := I) (M := M) g₀ hT N fseq _
    ((hpack N).2.2.1) ((hpack N).2.2.2.2.2)
  refine ⟨fseq, hmode, ?_, A, B, ε, hgate, hε, hbudget⟩
  exact galerkinEnergyPath_of_integral_bound (I := I) (M := M) g₀ g₀ hT
    hsol.threshold_lt_one hsol.threshold_nonneg hsol.threshold_le_third hsol.top_nonneg hsol.base_nonneg hsol.slope_nonneg hsol.outer_pos hsol.realize_pos
    hsol.metric_realization hsol.smoothCore_continuous hsol.remainder_lipschitz fseq (fun N => (hpack N).2.1)
    (fun N => (hpack N).2.2.1) (Bd := ((1 + T) *
      (lowRegularityStateRadius Ctop B1 ρ P / 4)) ^ 2) hL2H3
    hlo.toHasGalerkinEnergyThreeBound hε habs3

theorem exists_galerkin_approximation_background
    (g₀ g_bg : SmoothRiemannianMetric I M) (K : LowRegularityBoundParameters)
    {Rcap Ctop₂ Kr2 Kr1 Kcap T : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1)
    (solution : MaximalRegularitySolutionSpace (I := I) (M := M) (g := g₀) (r := 0) (s := 2)
      ((1 : ℕ) : ℝ) T)
    (fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hlo : IsAdaptedBackgroundLowRegularitySolution (I := I) (M := M) g₀ g_bg K hT hT1
      solution fLo Rcap Ctop₂ Kr2 Kr1 Kcap) :
    ∃ (fseq : ℕ → timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T),
      GalerkinApproximation (I := I) (M := M) g₀ g_bg
        K.threshold K.top K.slope K.outer K.realize fLo fseq := by
  classical
  have hsol := hlo.toIsBackgroundLowRegularitySolutionAt
  obtain ⟨fseq, _hconv, hmode, hpack⟩ :=
    exists_galerkin_projected_forcing_sequence_with_mode_convergence_background (I := I) (M := M) g₀ g_bg K hT hT1 solution fLo hsol
  obtain ⟨A, B, hgate, hA3, hB3, ε, hε, hbudget⟩ := hlo.exists_absorption_constants_and_margin
  have hstate : 0 ≤ lowRegularityStateRadius K.top K.slope K.outer K.realize :=
    (lowRegularityStateRadius_pos K.top_nonneg K.slope_nonneg K.outer_pos K.realize_pos).le
  have hdom3 := energyLadder_absorption_coefficient_le hA3 hB3 hsol.threshold_nonneg hstate
  have habs3 :
      Ctop₂ * (Kcap * (K.threshold / (1 - K.threshold) ^ 2)) +
          Kr2 * lowRegularityStateRadius K.top K.slope K.outer K.realize +
          Kr1 * lowRegularityStateRadius K.top K.slope K.outer K.realize + ε < 1 := by
    linarith only [hdom3, hbudget]
  have hL2H3 (N : ℕ) := galerkin_energy_three_integral_bound (I := I) (M := M) g₀ hT N fseq _
    ((hpack N).2.2.1) ((hpack N).2.2.2.2.2)
  refine ⟨fseq, hmode, ?_, A, B, ε, hgate, hε, hbudget⟩
  exact galerkinEnergyPath_of_integral_bound (I := I) (M := M) g₀ g_bg hT
    K.threshold_lt hsol.threshold_nonneg hsol.threshold_le_third K.top_nonneg K.base_nonneg K.slope_nonneg K.outer_pos K.realize_pos
    hsol.metric_realization hsol.smoothCore_continuous hsol.remainder_lipschitz fseq (fun N => (hpack N).2.1)
    (fun N => (hpack N).2.2.1) (Bd := ((1 + T) *
      (lowRegularityStateRadius K.top K.slope K.outer K.realize / 4)) ^ 2) hL2H3
    hlo.toHasGalerkinEnergyThreeBoundBackground hε habs3

theorem exists_galerkin_approximation_converging_with_energy_five_bound
    (g₀ : SmoothRiemannianMetric I M)
    {δ Ctop B0 B1 D ρ P Rcap Ctop₂ Kr2 Kr1 Kcap T : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1)
    (fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hlo : IsAdaptedLowRegularitySolution (I := I) (M := M) (δ := δ) (Ctop := Ctop)
      (B0 := B0) (B1 := B1) (D := D) (ρ := ρ) (P := P)
      g₀ hT hT1 fLo Rcap Ctop₂ Kr2 Kr1 Kcap) :
    ∃ (fseq : ℕ → timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T),
      (∀ (i : TensorEigenIdx (I := I) (M := M) g₀ 0 2), ∀ t ∈ Set.Icc (0 : ℝ) T,
        Tendsto (fun N => galerkinSolutionMode (I := I) (M := M) g₀ fseq N t i) atTop
          (𝓝 (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
            (fun u => (timeModeCoeff (I := I) (M := M) fLo i) u) t))) ∧
      ∃ Φ : ℝ, ∀ N : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) T,
        galerkinEnergy (I := I) (M := M)
          (eigenIdxFinset (I := I) (M := M) g₀ N)
          (galerkinSolutionMode (I := I) (M := M) g₀ fseq N) 5 t ≤ Φ := by
  obtain ⟨fseq, hpath⟩ := exists_galerkin_approximation (I := I) (M := M)
    g₀ hT hT1 fLo hlo
  exact ⟨fseq, hpath.tendsto, hpath.energy_five⟩

theorem per_mode_limit_weighted_energy_five_bound
    (g₀ : SmoothRiemannianMetric I M)
    {δ Ctop B0 B1 D ρ P Rcap Ctop₂ Kr2 Kr1 Kcap T : ℝ}
    (hT : 0 < T) (hT1 : T ≤ 1)
    (fLo : timeL2 (TensorHs (I := I) (M := M) g₀ 0 2 ((1 : ℕ) : ℝ)) T)
    (hlo : IsAdaptedLowRegularitySolution (I := I) (M := M) (δ := δ) (Ctop := Ctop)
      (B0 := B0) (B1 := B1) (D := D) (ρ := ρ) (P := P)
      g₀ hT hT1 fLo Rcap Ctop₂ Kr2 Kr1 Kcap) :
    ∀ σ : ℝ, σ ≤ 5 → ∃ Cσ : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T,
      Summable (fun i => tensorSobolevWeight (I := I) (M := M) i σ *
          (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
            (fun u => (timeModeCoeff (I := I) (M := M) fLo i) u) t) ^ 2) ∧
        ∑' i, tensorSobolevWeight (I := I) (M := M) i σ *
            (perModeConvolution (TensorEigenIdx.lambda (I := I) (M := M) i)
              (fun u => (timeModeCoeff (I := I) (M := M) fLo i) u) t) ^ 2 ≤
          Cσ := by
  classical
  obtain ⟨fseq, hconv, Φ, hΦ⟩ := exists_galerkin_approximation_converging_with_energy_five_bound (I := I) (M := M)
    g₀ hT hT1 fLo hlo
  intro σ hσ
  exact ⟨Φ, weightedEnergyLimit_bound (I := I) (M := M) g₀ fLo fseq hconv hσ hΦ⟩

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
