/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Euclidean.Regularity.WeightedEquation
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.ChartBilinear.H1Compl
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Chart.Localization
import ReasLib.MeasureTheory.Function.LpSeminorm.Restriction

/-! # Mixed weak derivatives of a chart equation -/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem iterWeakPartial_snoc (p : ℝ≥0∞) {m : ℕ} (δ : Fin m → Fin d) (i : Fin d)
    (u : E → ℝ) (Ω : Set E) :
    iterWeakPartial p (m + 1) (Fin.snoc δ i) u Ω =
      chosenWeakPartialOrZero p i (iterWeakPartial p m δ u Ω) Ω := by
  rw [iterWeakPartial_succ_last, Fin.snoc_last, Fin.init_snoc]

theorem iterWeakPartial_cons_snoc (p : ℝ≥0∞) {m : ℕ} (a : Fin d) (δ : Fin m → Fin d)
    (i : Fin d) (u : E → ℝ) (Ω : Set E) :
    iterWeakPartial p (m + 2) (Fin.cons a (Fin.snoc δ i)) u Ω =
      chosenWeakPartialOrZero p i (iterWeakPartial p (m + 1) (Fin.cons a δ) u Ω) Ω := by
  simp only [iterWeakPartial_succ (j := m + 1), Fin.cons_zero, Fin.cons_succ]
  rw [iterWeakPartial_snoc, iterWeakPartial_succ, Fin.cons_zero]
  simp only [Fin.cons_succ]

theorem MemWkp.iterWeakPartial_cons_isWeak {p : ℝ≥0∞} (hp : 1 ≤ p)
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ} {m : ℕ} (hu : MemWkp (m + 1) p u Ω)
    (δ : Fin m → Fin d) (i : Fin d) :
    DeGiorgi.HasWeakPartialDeriv i (iterWeakPartial p (m + 1) (Fin.cons i δ) u Ω)
      (iterWeakPartial p m δ u Ω) Ω := by
  refine (chosenWeakPartialOrZero_isWeakPartial_of_mem
    (hu.iterWeakPartial_memW1p δ) i).congr_ae .rfl ?_
  simpa only [iterWeakPartial_succ, Fin.cons_zero, Fin.cons_succ] using
    (hu.iterWeakPartial_chosen_ae hp hΩ δ i).symm

end DifferentialGeometry.Analysis.Sobolev.Euclidean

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

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [CompactSpace M] in
lemma memLp_chart_iff_of_ae_zero_off (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hc : IsCompact K) (hs : K ⊆ Ω α)
    {p : ℝ≥0∞} {u : EuclN → ℝ} (hz : u =ᵐ[volume.restrict (Ω α \ K)] 0) :
    MemLp u p ((chartPulledWeightedMeasure g α).restrict (Ω α)) ↔
      MemLp u p (volume.restrict (Ω α)) := by
  apply memLp_euclideanChartMeasure_iff_of_ae_zero_off g α
    hc hs
  filter_upwards [indicator_ae_eq_of_ae_zero_on_sdiff
    hc.measurableSet hz] with x hx
  exact fun h => hx.symm.trans (Set.indicator_of_notMem h _)

/-- A weak chart equation at one multi-index. The zeroth order unknown
may be any real chart component. In particular the same equation governs a
localized scalar solution and every component of a tensor eigenfield. -/
structure IteratedChartData (g : SmoothRiemannianMetric I M) (α : M)
    (u : EuclN → ℝ) (m : ℕ) where
  directions : Fin m → Fin n
  diffChartForcing : EuclN → ℝ
  fChartEffective_memLp_weighted : MemLp diffChartForcing 2
    ((chartPulledWeightedMeasure g α).restrict (Ω α))
  m_diff_variational_identity :
    ∀ ψ : EuclN → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω α →
      (∫ y in Ω α, ∑ i : Fin n, ∑ j : Fin n,
        weightedInvGramOnEuclid g α i j y *
          iterWeakPartial 2 (m + 1) (Fin.cons i directions) u (Ω α) y *
          (fderiv ℝ ψ y) (EuclideanSpace.single j 1)) +
      (∫ y in Ω α, densityOnEuclid g α y * iterWeakPartial 2 m directions u (Ω α) y * ψ y) =
      ∫ y in Ω α, densityOnEuclid g α y * diffChartForcing y * ψ y

namespace ChartBilinearH1ComplData

variable {g : SmoothRiemannianMetric I M} {α : M}

omit [NeZero (Module.finrank ℝ E)]

lemma weakPartial_locallyIntegrableOn (B : ChartBilinearH1ComplData g α) (i : Fin n) :
    LocallyIntegrableOn (B.weakPartial i) (Ω α) volume := by
  apply (locallyIntegrableOn_iff (chartTargetEuclid_isOpen (I := I) α).isLocallyClosed).mpr
  intro K hs hc
  let _ : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hc.measure_lt_top (μ := volume)⟩
  exact (B.weak_partial_locally_memLp i K hc hs).integrable (by norm_num)

lemma weakPartial_ae_eq_chosen (B : ChartBilinearH1ComplData g α)
    {u : EuclN → ℝ} (he : B.uChart =ᵐ[volume.restrict (Ω α)] u)
    (hu : DeGiorgi.MemW1p 2 u (Ω α)) (i : Fin n) :
    B.weakPartial i =ᵐ[volume.restrict (Ω α)] chosenWeakPartialOrZero 2 i u (Ω α) :=
  DeGiorgi.HasWeakPartialDeriv.ae_eq_of_locallyIntegrableOn
    (chartTargetEuclid_isOpen (I := I) α) ((B.weak_partial_isWeakPartial i).congr_ae he .rfl)
    (chosenWeakPartialOrZero_isWeakPartial_of_mem hu i) (B.weakPartial_locallyIntegrableOn i)
    (locallyIntegrableOn_of_locallyIntegrable_restrict
      ((chosenWeakPartialOrZero_memLp_of_mem hu i).locallyIntegrable (by norm_num)))

/-- The source of a weak chart equation vanishes on every open set where
the solution vanishes. Only local integrability of the gradient is needed. -/
lemma fChart_ae_zero_on (B : ChartBilinearH1ComplData g α)
    {V : Set EuclN} (hV : IsOpen V) (hs : V ⊆ Ω α)
    (hu : B.uChart =ᵐ[volume.restrict V] 0) :
    B.fChart =ᵐ[volume.restrict V] 0 := by
  have hf : LocallyIntegrableOn B.fChart V volume := by
    apply (locallyIntegrableOn_iff hV.isLocallyClosed).mpr
    intro K hk hc
    let _ : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hc.measure_lt_top (μ := volume)⟩
    exact (memLp_volume_restrict_of_memLp_chartPulledWeightedMeasure
      B.f_chart_memLp_weighted hc hc.measurableSet (hk.trans hs)).integrable (by norm_num)
  have hw : ∀ᵐ y ∂volume, ∀ i, y ∈ V → B.weakPartial i y = 0 := by
    rw [ae_all_iff]
    intro i
    rw [← ae_restrict_iff' hV.measurableSet]
    exact (B.weak_partial_isWeakPartial i).ae_zero_on hV hs
      ((B.weakPartial_locallyIntegrableOn i).mono_set hs) hu
  have hd := hf.continuousOn_mul ((densityOnEuclid_continuousOn g α).mono hs) hV.isLocallyClosed
  suffices hz : ∀ᵐ y ∂volume, y ∈ V → densityOnEuclid g α y * B.fChart y = 0 by
    rw [EventuallyEq, ae_restrict_iff' hV.measurableSet]
    filter_upwards [hz] with y hy hyV
    exact (mul_eq_zero.mp (hy hyV)).resolve_left (densityOnEuclid_pos g α (hs hyV)).ne'
  apply hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero hd
  intro ψ hψ hc ht
  have hΩ := ht.trans hs
  have hz : ∀ y ∉ Ω α, ψ y • (densityOnEuclid g α y * B.fChart y) = 0 :=
    fun y hy => by rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hΩ h)), zero_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  simp only [smul_eq_mul, mul_comm (ψ _)]
  rw [← B.variational_identity ψ hψ hc hΩ]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add (0 : ℝ))
  · apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae hw] with y hy
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hv : y ∈ V
    · rw [hy i hv, mul_zero, zero_mul]
    · have hD : (fderiv ℝ ψ y) (EuclideanSpace.single j 1) = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun z => (fderiv ℝ ψ z) (EuclideanSpace.single j 1))
          (fun h => hv (ht (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j 1) h)))
      rw [hD, mul_zero]
  · apply integral_eq_zero_of_ae
    rw [EventuallyEq, ae_restrict_iff' hV.measurableSet] at hu
    filter_upwards [ae_restrict_of_ae hu] with y hy
    by_cases hv : y ∈ V
    · simp [hy hv]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hv (ht h)), mul_zero]
      rfl

end ChartBilinearH1ComplData

namespace IteratedChartData


def ofBase {g : SmoothRiemannianMetric I M} {α : M} {u : EuclN → ℝ}
    (B : ChartBilinearH1ComplData g α)
    (hu : B.uChart =ᵐ[volume.restrict (Ω α)] u)
    (hv : ∀ i, B.weakPartial i =ᵐ[volume.restrict (Ω α)]
      chosenWeakPartialOrZero 2 i u (Ω α)) :
    IteratedChartData g α u 0 where
  directions := Fin.elim0
  diffChartForcing := B.fChart
  fChartEffective_memLp_weighted := B.f_chart_memLp_weighted
  m_diff_variational_identity ψ hs hc ht := by
    refine Eq.trans ?_ (B.variational_identity ψ hs hc ht)
    apply congrArg₂ (· + ·)
    · refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.mpr hv] with x hx
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hx i]
      rfl
    · refine integral_congr_ae ?_
      filter_upwards [hu] with x hx
      rw [hx]
      rfl

/-- Recover the usual chart data without reselecting the gradient. The
cons-indexed representatives satisfy the weak derivative identity by
commutation, so the variational identity transfers definitionally. -/
def toChartData {g : SmoothRiemannianMetric I M} {α : M} {u : EuclN → ℝ} {m : ℕ}
    (D : IteratedChartData g α u m)
    {K : Set EuclN} (hc : IsCompact K) (hs : K ⊆ Ω α)
    (hu : MemWkp (m + 1) 2 u (Ω α)) (hz : u =ᵐ[volume.restrict (Ω α \ K)] 0) :
    ChartBilinearH1ComplData g α where
  uChart := iterWeakPartial 2 m D.directions u (Ω α)
  fChart := D.diffChartForcing
  weakPartial i := iterWeakPartial 2 (m + 1) (Fin.cons i D.directions) u (Ω α)
  u_chart_memLp_weighted :=
    (memLp_chart_iff_of_ae_zero_off g α hc hs (iterWeakPartial_ae_zero_on (by norm_num)
      ((chartTargetEuclid_isOpen (I := I) α).sdiff hc.isClosed) sdiff_subset hz D.directions)).mpr
        (hu.iterWeakPartial_memW1p D.directions).1
  f_chart_memLp_weighted := D.fChartEffective_memLp_weighted
  weak_partial_locally_memLp i _ _ hs :=
    (iterWeakPartial_memLp_of_memLp hu.memLp (Fin.cons i D.directions)).mono_measure
      (Measure.restrict_mono hs le_rfl)
  weak_partial_isWeakPartial :=
    hu.iterWeakPartial_cons_isWeak (by norm_num) (chartTargetEuclid_isOpen (I := I) α) D.directions
  variational_identity := D.m_diff_variational_identity

end IteratedChartData
end Laplacian.ChartBilinearH1Compl
end Analysis
end DifferentialGeometry

end
