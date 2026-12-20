/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.VariationalIdentity.Equation

/-! # The right-hand side after weak differentiation -/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian.ChartBilinearH1Compl

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Sobolev.Chart
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]

local notation "n" => Module.finrank ℝ E
local notation "Ω" α:max => chartTargetEuclid (I := I) (M := M) α
local notation "S" α:max => chartCutoffSupport (I := I) (M := M) α


/-- Division by the positive chart density, with the same support as the
partition of unity. -/
def localizeSource (g : SmoothRiemannianMetric I M) (α : M) (v : EuclN → ℝ) : EuclN → ℝ :=
  (S α).indicator fun x => v x / densityOnEuclid g α x

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
lemma localizeSource_eq_zero (g : SmoothRiemannianMetric I M) (α : M) (v : EuclN → ℝ)
    {x : EuclN} (hx : x ∉ S α) : localizeSource g α v x = 0 :=
  Set.indicator_of_notMem hx _

omit [NeZero (Module.finrank ℝ E)] in
lemma localizeSource_ae_zero (g : SmoothRiemannianMetric I M) (α : M) (v : EuclN → ℝ) :
    localizeSource g α v =ᵐ[volume.restrict (Ω α \ S α)] 0 := by
  filter_upwards [ae_restrict_mem (chartTarget_sdiff_cutoff_isOpen (I := I) α).measurableSet]
    with x hx using localizeSource_eq_zero g α v hx.2

omit [NeZero (Module.finrank ℝ E)] in
lemma density_mul_localizeSource_ae (g : SmoothRiemannianMetric I M) (α : M)
    {v : EuclN → ℝ} (hv : v =ᵐ[volume.restrict (Ω α \ S α)] 0) :
    (fun x => densityOnEuclid g α x * localizeSource g α v x) =ᵐ[volume.restrict (Ω α)] v := by
  refine EventuallyEq.trans ?_ (indicator_ae_eq_of_ae_zero_on_sdiff
    (chartCutoffSupport_measurableSet (I := I) α) hv)
  filter_upwards [ae_restrict_mem (chartTargetEuclid_isOpen (I := I) α).measurableSet] with x hx
  by_cases h : x ∈ S α
  · rw [localizeSource, Set.indicator_of_mem h, Set.indicator_of_mem h,
      mul_div_cancel₀ _ (densityOnEuclid_pos g α hx).ne']
  · rw [localizeSource_eq_zero _ _ _ h, mul_zero, Set.indicator_of_notMem h]

omit [NeZero (Module.finrank ℝ E)] in
lemma memLp_localizeSource (g : SmoothRiemannianMetric I M) (α : M)
    {v : EuclN → ℝ} {p : ℝ≥0∞} (hv : MemLp v p (volume.restrict (S α))) :
    MemLp (localizeSource g α v) p ((chartPulledWeightedMeasure g α).restrict (Ω α)) := by
  apply (memLp_chart_iff_of_ae_zero_off g α (chartCutoffSupport_isCompact α)
    (chartCutoffSupport_subset_target α) (localizeSource_ae_zero g α v)).mpr
  have hs := chartCutoffSupport_subset_target (I := I) α
  have hc := chartCutoffSupport_isCompact (I := I) α
  rw [localizeSource, memLp_indicator_iff_restrict hc.measurableSet.nullMeasurableSet,
    Measure.restrict_restrict_of_subset hs]
  simpa only [div_eq_mul_inv, one_mul, mul_comm] using
    hv.continuousOn_mul ((one_div_densityOnEuclid_contDiffOn g α).continuousOn.mono hs)
      hc hc.measurableSet

/-- The same chart operator acts on the unknown at order m, its gradient
at order m+1, and the right-hand side obtained at the previous step. -/
def iteratedSourceNumerator (g : SmoothRiemannianMetric I M) (α : M)
    (u : EuclN → ℝ) {m : ℕ} (δ : Fin m → Fin n) (f : EuclN → ℝ) (l : Fin n) : EuclN → ℝ :=
  differentiatedSource 2 (Ω α) (weightedInvGramOnEuclid g α) (densityOnEuclid g α) l
    (iterWeakPartial 2 m δ u (Ω α))
    (fun i => iterWeakPartial 2 (m + 1) (Fin.cons i δ) u (Ω α)) f

def chartSourceStep (g : SmoothRiemannianMetric I M) (α : M)
    (u : EuclN → ℝ) {m : ℕ} (δ : Fin m → Fin n) (f : EuclN → ℝ) (l : Fin n) : EuclN → ℝ :=
  localizeSource g α (iteratedSourceNumerator g α u δ f l)

omit [NeZero (Module.finrank ℝ E)] in
theorem chartSourceStep_memLp (g : SmoothRiemannianMetric I M) (α : M)
    {u : EuclN → ℝ} {m : ℕ} (δ : Fin m → Fin n) {f : EuclN → ℝ} (l : Fin n)
    (hu : MemLp u 2 (volume.restrict (Ω α)))
    (hf : MemLp f 2 ((chartPulledWeightedMeasure g α).restrict (Ω α))) :
    MemLp (chartSourceStep g α u δ f l) 2 ((chartPulledWeightedMeasure g α).restrict (Ω α)) := by
  have hc := chartCutoffSupport_isCompact (I := I) α
  have hs := chartCutoffSupport_subset_target (I := I) α
  have hμ := Measure.restrict_mono_set (volume : Measure EuclN) hs
  apply memLp_localizeSource
  refine differentiatedSource_of_smoothLinearCombination 2 (chartTargetEuclid_isOpen (I := I) α)
    (weightedInvGramOnEuclid_contDiffOn g α) (densityOnEuclid_contDiffOn g α) l
    (fun _ : Unit => iterWeakPartial 2 m δ u (Ω α))
    (fun _ i => iterWeakPartial 2 (m + 1) (Fin.cons i δ) u (Ω α)) (fun _ => f)
    (IsClosedUnderSmoothLinearCombinations.memLp volume hc hc.measurableSet hs 2)
    (fun i _ => (iterWeakPartial_memLp_of_memLp hu (Fin.cons i δ)).mono_measure hμ)
    (fun _ j _ => (chosenWeakPartialOrZero_memLp j _).mono_measure hμ)
    (fun _ => (iterWeakPartial_memLp_of_memLp hu δ).mono_measure hμ)
    (fun _ => memLp_volume_restrict_of_memLp_chartPulledWeightedMeasure
      (g := g) (α := α) hf hc hc.measurableSet hs)
    (fun _ => (chosenWeakPartialOrZero_memLp l _).mono_measure hμ) ()

omit [NeZero (Module.finrank ℝ E)] in
theorem iteratedSourceNumerator_ae_zero (g : SmoothRiemannianMetric I M) (α : M)
    {u : EuclN → ℝ} {m : ℕ} (δ : Fin m → Fin n) {f : EuclN → ℝ} (l : Fin n)
    (hu : u =ᵐ[volume.restrict (Ω α \ S α)] 0) (hf : f =ᵐ[volume.restrict (Ω α \ S α)] 0) :
    iteratedSourceNumerator g α u δ f l =ᵐ[volume.restrict (Ω α \ S α)] 0 := by
  have ho := chartTarget_sdiff_cutoff_isOpen (I := I) α
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have h {k : ℕ} (β : Fin k → Fin n) := iterWeakPartial_ae_zero_on hp ho sdiff_subset hu β
  exact differentiatedSource_of_smoothLinearCombination 2 (chartTargetEuclid_isOpen (I := I) α)
    (weightedInvGramOnEuclid_contDiffOn g α) (densityOnEuclid_contDiffOn g α) l
    (fun _ : Unit => iterWeakPartial 2 m δ u (Ω α))
    (fun _ i => iterWeakPartial 2 (m + 1) (Fin.cons i δ) u (Ω α)) (fun _ => f)
    (IsClosedUnderSmoothLinearCombinations.ae_zero (volume.restrict (Ω α \ S α)))
    (fun i _ => h (Fin.cons i δ))
    (fun i j _ => chosenWeakPartialOrZero_ae_zero_on hp ho sdiff_subset (h (Fin.cons i δ)) j)
    (fun _ => h δ) (fun _ => hf)
    (fun _ => chosenWeakPartialOrZero_ae_zero_on hp ho sdiff_subset hf l) ()

/-- One weak differentiation. Commuting the gradient costs no derivative
beyond the two already required to differentiate the principal part. -/
def IteratedChartData.step {g : SmoothRiemannianMetric I M} {α : M}
    {u : EuclN → ℝ} {m : ℕ} (D : IteratedChartData g α u m) (l : Fin n)
    (hu : MemWkp (m + 2) 2 u (Ω α)) (hz : u =ᵐ[volume.restrict (Ω α \ S α)] 0)
    (hf : DeGiorgi.MemW1p 2 D.diffChartForcing (Ω α))
    (hzf : D.diffChartForcing =ᵐ[volume.restrict (Ω α \ S α)] 0) :
    IteratedChartData g α u (m + 1) where
  directions := Fin.snoc D.directions l
  diffChartForcing := chartSourceStep g α u D.directions D.diffChartForcing l
  fChartEffective_memLp_weighted :=
    chartSourceStep_memLp g α _ _ hu.memLp D.fChartEffective_memLp_weighted
  m_diff_variational_identity ψ hs hc ht := by
    have h := differentiated_variational_identity (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (chartTargetEuclid_isOpen (I := I) α) (weightedInvGramOnEuclid_contDiffOn g α)
      (densityOnEuclid_contDiffOn g α) (hu.le_succ.iterWeakPartial_memW1p D.directions)
      (fun i => hu.iterWeakPartial_memW1p (Fin.cons i D.directions)) hf
      D.m_diff_variational_identity l hs hc ht
    simp only [iterWeakPartial_cons_snoc, iterWeakPartial_snoc]
    refine h.trans (integral_congr_ae ?_)
    filter_upwards [density_mul_localizeSource_ae g α
      (iteratedSourceNumerator_ae_zero g α D.directions l hz hzf)] with x hx
    exact congrArg (· * ψ x) hx.symm

end Laplacian.ChartBilinearH1Compl
end Analysis
end DifferentialGeometry

end
