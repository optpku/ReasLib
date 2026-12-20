/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.MeasureTheory.Function.LpSpace.Multiplier
import ReasLib.MeasureTheory.Function.LpSeminorm.Restriction
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Chart.MeasureComparison
import ReasLib.MeasureTheory.Measure.WithDensity
import ReasLib.MeasureTheory.Function.LpSpace.ChangeMeasureLeSmul

/-!
# Pullback of Riemannian volume in Euclidean chart coordinates

The weighted Euclidean measure on the chart target pushes forward to the chart
measure, which is a restriction of Riemannian volume. This gives a contraction
on Lᵖ for the whole target. On compact subsets the density bounds also allow
us to use Lebesgue measure.
-/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal
open DifferentialGeometry.Analysis.Sobolev.Chart

namespace DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- The inverse chart in Euclidean coordinates, used only on the chart target. -/
def chartInverseEuclidean (α : M) (z : Eucl) : M :=
  (extChartAt I α).symm ((toEuclidean (E := E)).symm z)

def chartDensityOnEuclidean (g : SmoothRiemannianMetric I M) (α : M) (z : Eucl) : ℝ :=
  chartDensity g α (chartInverseEuclidean (I := I) α z)

/-- The density is geometrically meaningful on the chart target. -/
abbrev euclideanChartMeasure (g : SmoothRiemannianMetric I M) (α : M) : MeasureTheory.Measure Eucl :=
  volume.withDensity (fun z ↦ ENNReal.ofReal (chartDensityOnEuclidean g α z))

variable (g : SmoothRiemannianMetric I M) (α : M)

omit [IsManifold I ∞ M] in
theorem chartInverseEuclidean_toEuclidean (y : E) :
    chartInverseEuclidean (I := I) α (toEuclidean y) = (extChartAt I α).symm y := by
  rw [chartInverseEuclidean, ContinuousLinearEquiv.symm_apply_apply]

theorem chartDensityOnEuclidean_toEuclidean (y : E) :
    chartDensityOnEuclidean g α (toEuclidean y) = chartDensity g α ((extChartAt I α).symm y) := by
  rw [chartDensityOnEuclidean, chartInverseEuclidean_toEuclidean]

local notation "Ω" => chartTargetEuclid (I := I) α
local notation "ν" => MeasureTheory.Measure.restrict (euclideanChartMeasure g α) Ω

omit [IsManifold I ∞ M] in
theorem mapsTo_toEuclidean_symm_chartTargetEuclid :
    MapsTo (toEuclidean (E := E)).symm Ω (extChartAt I α).target := by
  rw [chartTargetEuclid_eq_preimage_symm]
  exact fun _ hz => hz

omit [IsManifold I ∞ M] in
theorem mapsTo_chartInverseEuclidean :
    MapsTo (chartInverseEuclidean (I := I) α) Ω (chartAt H α).source := by
  rw [← extChartAt_source_eq_chartAt_source (I := I)]
  exact fun _ hz => (extChartAt I α).map_target
    (mapsTo_toEuclidean_symm_chartTargetEuclid (I := I) α hz)

theorem contMDiffOn_chartInverseEuclidean :
    ContMDiffOn 𝓘(ℝ, Eucl) I ∞ (chartInverseEuclidean (I := I) α) Ω := by
  exact (contMDiffOn_extChartAt_symm (I := I) α).comp
    ((contMDiff_iff_contDiff (n := (⊤ : ℕ∞))).mpr
      (toEuclidean (E := E)).symm.contDiff).contMDiffOn
    (mapsTo_toEuclidean_symm_chartTargetEuclid (I := I) α)

theorem chartDensityOnEuclidean_contDiffOn :
    ContDiffOn ℝ ∞ (chartDensityOnEuclidean g α) Ω := by
  apply (contMDiffOn_iff_contDiffOn).mp
  exact (chartDensity_contMDiffOn g α).comp (contMDiffOn_chartInverseEuclidean (I := I) α)
    (mapsTo_chartInverseEuclidean (I := I) α)

theorem chartDensityOnEuclidean_pos {z : Eucl} (hz : z ∈ Ω) :
    0 < chartDensityOnEuclidean g α z :=
  chartDensity_pos_on_target g α (mapsTo_toEuclidean_symm_chartTargetEuclid (I := I) α hz)

theorem chartDensityOnEuclidean_bounds {K : Set Eucl} (hK : IsCompact K) (hs : K ⊆ Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K,
      chartDensityOnEuclidean g α z ≤ C ∧ 1 ≤ C * chartDensityOnEuclidean g α z :=
  hK.exists_pos_mul_bounds ((chartDensityOnEuclidean_contDiffOn g α).continuousOn.mono hs)
    fun _ hz => chartDensityOnEuclidean_pos g α (hs hz)

theorem measurePreserving_toEuclidean_symm_weighted :
    MeasurePreserving (toEuclidean (E := E)).symm ν
      (((modelHaar (E := E)).restrict (extChartAt I α).target).withDensity
        (fun y ↦ ENNReal.ofReal (chartDensity g α ((extChartAt I α).symm y)))) := by
  rw [euclideanChartMeasure, restrict_withDensity (chartTargetEuclid_measurableSet (I := I) α)]
  let w := fun y : E ↦ ENNReal.ofReal (chartDensity g α ((extChartAt I α).symm y))
  exact (measurePreserving_chartTargetEuclid (I := I) α).withDensity_comp_emb
    (toEuclidean (E := E)).symm.toHomeomorph.measurableEmbedding w

theorem aemeasurable_chartInverseEuclidean :
    AEMeasurable (chartInverseEuclidean (I := I) α) ν := by
  rw [euclideanChartMeasure, restrict_withDensity (chartTargetEuclid_measurableSet (I := I) α)]
  exact ((continuousOn_symm_toEuclideanSymm (I := I) α).aemeasurable
    (chartTargetEuclid_measurableSet (I := I) α)).mono_ac (withDensity_absolutelyContinuous _ _)

theorem map_chartInverseEuclidean :
    (ν).map (chartInverseEuclidean (I := I) α) = chartLocalMeasure g α := by
  have h := measurePreserving_toEuclidean_symm_weighted g α
  have hm : AEMeasurable (extChartAt I α).symm ((ν).map (toEuclidean (E := E)).symm) := by
    rw [h.map_eq]
    exact (aemeasurable_extChartAt_symm_restrict_target (I := I) α).mono_ac
      (withDensity_absolutelyContinuous _ _)
  exact (hm.map_map_of_aemeasurable h.aemeasurable).symm.trans
    (congrArg (fun μ ↦ Measure.map (extChartAt I α).symm μ) h.map_eq)

/-- Positivity of the metric density gives the same almost-everywhere
relation as Lebesgue measure, even on a noncompact chart. -/
theorem ae_euclideanChartMeasure_iff {P : Eucl → Prop} :
    (∀ᵐ z ∂ν, P z) ↔ ∀ᵐ z ∂volume.restrict Ω, P z := by
  have ht := chartTargetEuclid_measurableSet (I := I) α
  have hm := ((chartDensityOnEuclidean_contDiffOn g α).continuousOn.aemeasurable ht
    (μ := volume)).ennreal_ofReal
  rw [euclideanChartMeasure, restrict_withDensity ht, ae_withDensity_iff' hm]
  refine ⟨fun h => ?_, fun h => h.mono fun _ hp _ => hp⟩
  filter_upwards [h, ae_restrict_mem ht] with z hz hΩ
  exact hz (ENNReal.ofReal_pos.mpr (chartDensityOnEuclidean_pos g α hΩ)).ne'

theorem integral_euclideanChartMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Eucl → F) :
    ∫ z, f z ∂ν = ∫ z in Ω, chartDensityOnEuclidean g α z • f z := by
  have ht := chartTargetEuclid_measurableSet (I := I) α
  have hm := ((chartDensityOnEuclidean_contDiffOn g α).continuousOn.aemeasurable ht
    (μ := volume)).ennreal_ofReal
  rw [euclideanChartMeasure, restrict_withDensity ht,
    integral_withDensity_eq_integral_toReal_smul₀ hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun ht fun z hz => ?_
  rw [ENNReal.toReal_ofReal (chartDensityOnEuclidean_pos g α hz).le]

theorem integral_chartLocalMeasure_eq_euclideanChartMeasure
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F}
    (hf : AEStronglyMeasurable f (chartLocalMeasure g α)) :
    ∫ x, f x ∂chartLocalMeasure g α = ∫ z, f (chartInverseEuclidean (I := I) α z) ∂ν := by
  rw [← map_chartInverseEuclidean g α] at hf ⊢
  exact integral_map (aemeasurable_chartInverseEuclidean g α) hf

/-- On compact subsets the two measures are comparable, with one constant in both directions. -/
theorem euclideanChartMeasure_bounds {K : Set Eucl} (hK : IsCompact K) (hs : K ⊆ Ω) :
    ∃ C : ℝ, 0 < C ∧
      (euclideanChartMeasure g α).restrict K ≤ ENNReal.ofReal C • volume.restrict K ∧
      volume.restrict K ≤ ENNReal.ofReal C • (euclideanChartMeasure g α).restrict K := by
  obtain ⟨C, hC, hb⟩ := chartDensityOnEuclidean_bounds g α hK hs
  rw [euclideanChartMeasure, restrict_withDensity hK.measurableSet]
  have ha := ae_restrict_mem (μ := (volume : MeasureTheory.Measure Eucl)) hK.measurableSet
  exact ⟨C, hC, Measure.withRealDensity_le_smul (ha.mono fun z hz ↦ (hb z hz).1),
    Measure.le_smul_withRealDensity hC.le (ha.mono fun z hz ↦ (hb z hz).2)⟩

theorem euclideanChartMeasure_lt_top_of_isCompact {K : Set Eucl}
    (hK : IsCompact K) (hs : K ⊆ Ω) : euclideanChartMeasure g α K < ⊤ := by
  obtain ⟨C, _, h, _⟩ := euclideanChartMeasure_bounds g α hK hs
  have hu := h univ
  rw [Measure.smul_apply, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
    smul_eq_mul] at hu
  exact hu.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top)

/-- Compact essential support in one chart suffices for both directions of the
weighted Lᵖ comparison, including the endpoint exponents. -/
theorem memLp_euclideanChartMeasure_iff_of_ae_zero_off
    {F : Type*} [NormedAddCommGroup F] {p : ℝ≥0∞} {f : Eucl → F} {K : Set Eucl}
    (hK : IsCompact K) (hs : K ⊆ Ω) (hz : ∀ᵐ z ∂volume.restrict Ω, z ∉ K → f z = 0) :
    MemLp f p ν ↔ MemLp f p (volume.restrict Ω) := by
  obtain ⟨C, _, h₁, h₂⟩ := euclideanChartMeasure_bounds g α hK hs
  constructor
  · intro hf
    refine hf.of_restrict_le_smul hK.measurableSet.nullMeasurableSet hz
      (ENNReal.ofReal_ne_top (r := C)) ?_
    rw [Measure.restrict_restrict_of_subset hs]
    refine h₂.trans fun s => ?_
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_right (Measure.restrict_mono_set _ hs s) _
  · intro hf
    refine hf.of_restrict_le_smul hK.measurableSet.nullMeasurableSet
      ((ae_euclideanChartMeasure_iff g α).mpr hz) (ENNReal.ofReal_ne_top (r := C)) ?_
    rw [Measure.restrict_restrict_of_subset hs]
    refine h₁.trans fun s => ?_
    rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_right (Measure.restrict_mono_set _ hs s) _

/-- Restriction to any subset of a fixed compact set has the same comparison constant. -/
theorem volume_restrict_le_smul_euclideanChartMeasure {K : Set Eucl}
    (hK : IsCompact K) (hs : K ⊆ Ω) :
    ∃ C : ℝ, 0 < C ∧ volume.restrict K ≤ ENNReal.ofReal C • ν := by
  obtain ⟨C, hC, _, h⟩ := euclideanChartMeasure_bounds g α hK hs
  refine ⟨C, hC, h.trans ?_⟩
  intro s
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_right (Measure.restrict_mono_set _ hs s) _

theorem eLpNorm_volume_restrict_le_euclideanChartMeasure
    {K : Set Eucl} (hK : IsCompact K) (hs : K ⊆ Ω) (p : ℝ≥0∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Eucl → ℝ,
      eLpNorm f p (volume.restrict K) ≤ ENNReal.ofReal C * eLpNorm f p ν := by
  obtain ⟨C, hC, h⟩ := volume_restrict_le_smul_euclideanChartMeasure g α hK hs
  refine ⟨C ^ (1 / p).toReal, Real.rpow_pos_of_pos hC _, fun f => ?_⟩
  rw [← ENNReal.ofReal_rpow_of_pos hC]
  exact eLpNorm_le_of_measure_le_smul h

/-- A common compact essential support suffices to bound the weighted seminorm.
The function need not be measurable and the exponent may be infinite. -/
theorem eLpNorm_euclideanChartMeasure_le_of_ae_zero_off
    {F : Type*} [NormedAddCommGroup F] {K : Set Eucl}
    (hK : IsCompact K) (hs : K ⊆ Ω) (p : ℝ≥0∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Eucl → F,
      (∀ᵐ z ∂volume.restrict Ω, z ∉ K → f z = 0) →
      eLpNorm f p ν ≤ ENNReal.ofReal C * eLpNorm f p (volume.restrict Ω) := by
  obtain ⟨C, hC, h, _⟩ := euclideanChartMeasure_bounds g α hK hs
  refine ⟨C ^ (1 / p).toReal, Real.rpow_pos_of_pos hC _, fun f hz => ?_⟩
  rw [← ENNReal.ofReal_rpow_of_pos hC]
  refine eLpNorm_le_of_restrict_le_smul hK.measurableSet.nullMeasurableSet
    ((ae_euclideanChartMeasure_iff g α).mpr hz) ?_
  rw [Measure.restrict_restrict_of_subset hs]
  refine h.trans fun s => ?_
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul_right (Measure.restrict_mono_set _ hs s) _

/-- Bound the image of a continuous operator into Lebesgue Lᵖ in the
Riemannian chart measure. This applies to both types of chart cutoff. -/
theorem eLpNorm_euclideanChartMeasure_clm_le
    {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {K : Set Eucl} (hK : IsCompact K) (hs : K ⊆ Ω)
    (T : X →L[ℝ] Lp F p (volume.restrict Ω))
    (hz : ∀ x, ∀ᵐ z ∂volume.restrict Ω, z ∉ K → T x z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : X,
      eLpNorm (T x) p ν ≤ ENNReal.ofReal C * ENNReal.ofReal ‖x‖ := by
  obtain ⟨C, hC, h⟩ :=
    eLpNorm_euclideanChartMeasure_le_of_ae_zero_off (F := F) g α hK hs p
  refine ⟨C * ‖T‖, mul_nonneg hC.le (norm_nonneg _), fun x => (h _ (hz x)).trans ?_⟩
  rw [← Lp.enorm_def, ← ofReal_norm, ENNReal.ofReal_mul hC.le, mul_assoc,
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (T.le_opNorm x)) _

variable [T2Space M] [SigmaCompactSpace M]

theorem integral_riemannianVolumeMeasure_eq_euclideanChartMeasure_of_support
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F}
    (hf : AEStronglyMeasurable f (riemannianVolumeMeasure I M g))
    (hs : ∀ x, x ∉ (chartAt H α).source → f x = 0) :
    ∫ x, f x ∂riemannianVolumeMeasure I M g =
      ∫ z, f (chartInverseEuclidean (I := I) α z) ∂ν :=
  (integral_riemannianVolumeMeasure_eq_chartLocalMeasure_of_support g α hs).trans
    (integral_chartLocalMeasure_eq_euclideanChartMeasure g α
      (hf.mono_measure (chartLocalMeasure_le_riemannianVolumeMeasure g α)))

theorem map_chartInverseEuclidean_le :
    (ν).map (chartInverseEuclidean (I := I) α) ≤ riemannianVolumeMeasure I M g :=
  (map_chartInverseEuclidean g α).le.trans (chartLocalMeasure_le_riemannianVolumeMeasure g α)

theorem eLpNorm_comp_chartInverseEuclidean_le {F : Type*} [NormedAddCommGroup F]
    {f : M → F} (hf : AEStronglyMeasurable f (riemannianVolumeMeasure I M g)) (p : ℝ≥0∞) :
    eLpNorm (f ∘ chartInverseEuclidean (I := I) α) p ν ≤
      eLpNorm f p (riemannianVolumeMeasure I M g) := by
  have h := map_chartInverseEuclidean_le g α
  rw [← eLpNorm_map_measure (hf.mono_measure h) (aemeasurable_chartInverseEuclidean g α)]
  exact eLpNorm_mono_measure _ h

/-- A partition weight can only reduce the norm. No compactness of the chart
or restriction on the exponent is necessary. -/
theorem eLpNorm_chartPushed_weighted_le
    (ρ : SmoothPartitionOfUnity M I M univ) {u : M → ℝ} (hu : Measurable u) (p : ℝ≥0∞) :
    eLpNorm (chartPushed ρ α u) p ν ≤ eLpNorm u p (riemannianVolumeMeasure I M g) := by
  have hρ : Measurable (fun x => ρ α x * u x) := (ρ α).contMDiff.continuous.measurable.mul hu
  refine (eLpNorm_comp_chartInverseEuclidean_le g α hρ.aestronglyMeasurable p).trans
    (eLpNorm_mono hρ.aestronglyMeasurable fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (ρ.nonneg α x)]
  exact mul_le_of_le_one_left (norm_nonneg _) (ρ.le_one α x)

theorem memLp_comp_chartInverseEuclidean {F : Type*} [NormedAddCommGroup F]
    {f : M → F} {p : ℝ≥0∞} (hf : MemLp f p (riemannianVolumeMeasure I M g)) :
    MemLp (f ∘ chartInverseEuclidean (I := I) α) p ν :=
  (hf.mono_measure (map_chartInverseEuclidean_le g α)).comp_of_map
    (aemeasurable_chartInverseEuclidean g α)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

def chartWeightedPullback :
    Lp F p (riemannianVolumeMeasure I M g) →L[ℝ] Lp F p ν :=
  Lp.compOfMapLeSMul (aemeasurable_chartInverseEuclidean g α) ENNReal.one_ne_top
    (by simpa only [one_smul] using map_chartInverseEuclidean_le g α)

theorem chartWeightedPullback_coeFn (f : Lp F p (riemannianVolumeMeasure I M g)) :
    chartWeightedPullback g α f =ᵐ[ν] f ∘ chartInverseEuclidean (I := I) α :=
  Lp.coeFn_compOfMapLeSMul _ _ _ _

theorem chartWeightedPullback_coeFn_raw (f : Lp ℝ p (riemannianVolumeMeasure I M g)) :
    chartWeightedPullback g α f =ᵐ[ν] chartPushedRaw I α f := by
  refine (chartWeightedPullback_coeFn g α f).trans ?_
  filter_upwards [ae_restrict_mem (chartTargetEuclid_measurableSet (I := I) α)] with z hz
  exact (chartPushedRaw_apply_of_mem α f hz).symm

theorem chartWeightedPullback_coeFn_volume (f : Lp F p (riemannianVolumeMeasure I M g)) :
    chartWeightedPullback g α f =ᵐ[volume.restrict Ω] f ∘ chartInverseEuclidean (I := I) α :=
  (ae_euclideanChartMeasure_iff g α).mp (chartWeightedPullback_coeFn g α f)

theorem norm_chartWeightedPullback_le :
    ‖(chartWeightedPullback g α : Lp F p (riemannianVolumeMeasure I M g) →L[ℝ] Lp F p ν)‖ ≤ 1 := by
  unfold chartWeightedPullback
  refine (Lp.norm_compOfMapLeSMul_le _ _ _).trans ?_
  simp

variable (ρ : SmoothPartitionOfUnity M I M univ)

private theorem norm_partition_le_one :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, ‖ρ α x‖ ≤ 1 :=
  Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (ρ.nonneg α x)]
    exact ρ.le_one α x

/-- Localize by a partition and pull back in the metric density. -/
def chartPartitionPullback :
    Lp F p (riemannianVolumeMeasure I M g) →L[ℝ] Lp F p ν :=
  (chartWeightedPullback g α).comp <|
    Lp.smulOfBound (ρ α).contMDiff.continuous.aestronglyMeasurable (norm_partition_le_one g α ρ)

theorem norm_chartPartitionPullback_le :
    ‖(chartPartitionPullback g α ρ : Lp F p (riemannianVolumeMeasure I M g) →L[ℝ] Lp F p ν)‖ ≤ 1 := by
  unfold chartPartitionPullback
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (Lp.norm_smulOfBound_le _ _ zero_le_one)).trans (norm_chartWeightedPullback_le g α)

theorem chartPartitionPullback_coeFn (f : Lp ℝ p (riemannianVolumeMeasure I M g))
    {v : M → ℝ} (hv : f =ᵐ[riemannianVolumeMeasure I M g] v) :
    chartPartitionPullback g α ρ f =ᵐ[ν] chartPushed ρ α v := by
  unfold chartPartitionPullback
  rw [ContinuousLinearMap.comp_apply]
  refine (chartWeightedPullback_coeFn g α _).trans ?_
  have he := Lp.coeFn_smulOfBound (ρ α).contMDiff.continuous.aestronglyMeasurable
    (norm_partition_le_one g α ρ) f
  have hae := (MeasureTheory.Measure.absolutelyContinuous_of_le
    (map_chartInverseEuclidean_le g α)).ae_le (he.and hv)
  filter_upwards [MeasureTheory.Measure.tendsto_ae_map
    (aemeasurable_chartInverseEuclidean g α) hae] with z hz
  exact hz.1.trans (congrArg (ρ α (chartInverseEuclidean (I := I) α z) * ·) hz.2)

end DifferentialGeometry.Integral.Measure
