/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.Iterated.VariationalIdentity.Equation
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.ChartHk.H2NonSmoothQuant
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Approximation.Density.Smooth
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.ZeroExtension

/-! # Second-order interior estimates for weak chart equations -/

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Euclidean

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)


/-- Decompose a Sobolev norm using any representatives of the weak gradient. -/
theorem wkpNorm_succ_eq_of_hasWeakPartialDeriv {p : ℝ≥0∞} (hp : 1 ≤ p)
    {U : Set E} (hU : IsOpen U) (k : ℕ) {u : E → ℝ} {v : Fin d → E → ℝ}
    (hu : DeGiorgi.MemW1p p u U)
    (hv : ∀ i, LocallyIntegrable (v i) (volume.restrict U))
    (hw : ∀ i, DeGiorgi.HasWeakPartialDeriv i (v i) u U) :
    iteratedWeakSobolevNorm (k + 1) p u U =
      eLpNorm u p (volume.restrict U) + ∑ i, iteratedWeakSobolevNorm k p (v i) U := by
  rw [wkpNorm_succ_eq_eLpNorm_add_sum_partial]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ =>
    wkpNorm_congr_ae hp hU (chosenWeakPartialOrZero_ae_eq_of_isWeak hp hU hu (hv i) (hw i)))

/-- Sobolev membership and the precise norm of a function with a weak Hessian. -/
theorem wkpNorm_two_of_weak_hessian {p : ℝ≥0∞} (hp : 1 ≤ p)
    {U : Set E} (hU : IsOpen U) {u : E → ℝ} {v : Fin d → E → ℝ} {H : Fin d → Fin d → E → ℝ}
    (hu : MemLp u p (volume.restrict U))
    (hv : ∀ i, MemLp (v i) p (volume.restrict U))
    (hw : ∀ i, DeGiorgi.HasWeakPartialDeriv i (v i) u U)
    (hH : ∀ i j, MemLp (H i j) p (volume.restrict U))
    (hd : ∀ i j, DeGiorgi.HasWeakPartialDeriv j (H i j) (v i) U) :
    MemWkp 2 p u U ∧ iteratedWeakSobolevNorm 2 p u U =
      (eLpNorm u p (volume.restrict U) + ∑ i, eLpNorm (v i) p (volume.restrict U)) +
        ∑ i, ∑ j, eLpNorm (H i j) p (volume.restrict U) := by
  have hv' (i) : DeGiorgi.MemW1p p (v i) U :=
    ⟨hv i, fun j => ⟨_, hH i j, hd i j⟩⟩
  have hu' := memWkp_two_of_hasWeakPartialDeriv hp hU hu hv' hw
  refine ⟨hu', ?_⟩
  rw [wkpNorm_succ_eq_of_hasWeakPartialDeriv hp hU 1 hu'.memW1p
    (fun i => (hv i).locallyIntegrable hp) hw, add_assoc, ← Finset.sum_add_distrib]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [wkpNorm_succ_eq_of_hasWeakPartialDeriv hp hU 0 (hv' i)
    (fun j => (hH i j).locallyIntegrable hp) (hd i)]
  simp only [wkpNorm_zero]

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


open DifferentialGeometry.Analysis.Laplacian.ChartH2NonSmooth

/-- On a relatively compact open set the same constants bound the Hessians of
all weak solutions. The larger compact set and the cutoff depend only on U. -/
private theorem exists_hessian_estimate
    (g : SmoothRiemannianMetric I M) (α : M)
    {U : Set EuclN} (ho : IsOpen U) (hc : IsCompact (closure U)) (hs : closure U ⊆ Ω α) :
    ∃ K : Set EuclN, IsCompact K ∧ K ⊆ Ω α ∧
    ∃ C_geom : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ,
      (∀ i k, 0 ≤ C_geom i k) ∧
      ∀ (D : ChartBilinearH1ComplData (I := I) (M := M) g α)
        (i k : Fin (Module.finrank ℝ E)),
        ∃ g_ik : EuclN → ℝ,
          MemLp g_ik 2 ((volume : Measure EuclN).restrict U) ∧
          DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) k g_ik
            (D.weakPartial i) U ∧
          eLpNorm g_ik 2 ((volume : Measure EuclN).restrict U) ≤
            ENNReal.ofReal (C_geom i k * Real.sqrt (
              (∑ l : Fin (Module.finrank ℝ E),
                (eLpNorm (D.weakPartial l) 2
                  ((volume : Measure EuclN).restrict K)).toReal ^ 2)
              + (eLpNorm D.uChart 2
                  ((volume : Measure EuclN).restrict K)).toReal ^ 2
              + (eLpNorm D.fChart 2
                  ((volume : Measure EuclN).restrict K)).toReal ^ 2)) := by
  obtain ⟨r, hr, hrΩ⟩ := hc.exists_cthickening_subset_open (chartTargetEuclid_isOpen (I := I) α) hs
  let V := Metric.thickening r (closure U)
  have hV : IsOpen V := Metric.isOpen_thickening
  have hUV : closure U ⊆ V := Metric.self_subset_thickening hr _
  have hVr : closure V ⊆ Metric.cthickening r (closure U) :=
    closure_minimal (Metric.thickening_subset_cthickening _ _) Metric.isClosed_cthickening
  have hVc : IsCompact (closure V) := hc.cthickening.of_isClosed_subset isClosed_closure hVr
  obtain ⟨_, η, _, _, hη, hηc, hηr, hηone, hηV⟩ :=
    exists_smooth_cutoff_with_neighborhood hc hV hUV
  obtain ⟨N, hN, hNη⟩ := exists_grad_bound_of_compactSupport_smooth hη hηc
  obtain ⟨δ, hδ, hδV⟩ := hηc.exists_cthickening_subset_open hV hηV
  refine ⟨closure V, hVc, hVr.trans hrΩ, ?_⟩
  exact exists_weak_second_partial_bound_by_geometric_constant (g := g) (α := α)
    hη hηc hηr hN.le hNη hV (hVr.trans hrΩ) hVc hηV (lt_min hr hδ)
    (fun h => (Metric.cthickening_mono (h.trans (min_le_right _ _)) _).trans hδV)
    (fun x hx => hηone x (Metric.self_subset_cthickening _ (subset_closure hx))) ho hc
    ((Metric.cthickening_mono (min_le_left _ _) _).trans hrΩ)

/-- The sum of first-order norms controls the square-root energy without a
factor depending on the number of components. -/
private lemma sqrt_energy_le {ι : Type*} [Fintype ι] (x : ι → ℝ≥0∞) (y z : ℝ≥0∞) :
    ENNReal.ofReal (Real.sqrt ((∑ i, (x i).toReal ^ 2) + y.toReal ^ 2 + z.toReal ^ 2)) ≤
      (y + ∑ i, x i) + z := by
  have hs : 0 ≤ ∑ i, (x i).toReal := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  have hsq : (∑ i, (x i).toReal ^ 2) ≤ (∑ i, (x i).toReal) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg
  have h : Real.sqrt ((∑ i, (x i).toReal ^ 2) + y.toReal ^ 2 + z.toReal ^ 2) ≤
      y.toReal + (∑ i, (x i).toReal) + z.toReal := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [mul_nonneg y.toReal_nonneg hs, mul_nonneg z.toReal_nonneg
      (add_nonneg y.toReal_nonneg hs)]
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_add (add_nonneg y.toReal_nonneg hs) z.toReal_nonneg,
    ENNReal.ofReal_add y.toReal_nonneg hs, ENNReal.ofReal_sum_of_nonneg
      (fun _ _ => ENNReal.toReal_nonneg)]
  gcongr <;> exact ENNReal.ofReal_toReal_le

namespace ChartBilinearH1ComplData

/-- First order data measured with the chosen representatives. No global
integrability of the derivatives is needed for the interior estimate. -/
def firstOrderNorm {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData g α) : ℝ≥0∞ :=
  eLpNorm D.uChart 2 (volume.restrict (Ω α)) +
    ∑ i, eLpNorm (D.weakPartial i) 2 (volume.restrict (Ω α))

omit [NeZero (Module.finrank ℝ E)] in
lemma firstOrderNorm_eq {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData g α)
    (h : ∀ i, D.weakPartial i =ᵐ[volume.restrict (Ω α)]
      chosenWeakPartialOrZero 2 i D.uChart (Ω α)) :
    D.firstOrderNorm = iteratedWeakSobolevNorm 1 2 D.uChart (Ω α) := by
  rw [firstOrderNorm, wkpNorm_succ_eq_eLpNorm_add_sum_partial]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [wkpNorm_zero]
  exact eLpNorm_congr_ae (h i)

omit [NeZero (Module.finrank ℝ E)] in
private lemma firstOrderNorm_mono {g : SmoothRiemannianMetric I M} {α : M}
    (D : ChartBilinearH1ComplData g α) {K : Set EuclN} (hs : K ⊆ Ω α) :
    eLpNorm D.uChart 2 (volume.restrict K) +
      ∑ i, eLpNorm (D.weakPartial i) 2 (volume.restrict K) ≤ D.firstOrderNorm := by
  have h := Measure.restrict_mono_set (volume : Measure EuclN) hs
  exact add_le_add (eLpNorm_mono_measure _ h)
    (Finset.sum_le_sum fun _ _ => eLpNorm_mono_measure _ h)

/-- Uniform interior regularity for the weak chart equation. The right-hand
side is measured in the Riemannian measure, and the first-order data in
Lebesgue measure, independently of the chosen solution. -/
theorem interior_estimate (g : SmoothRiemannianMetric I M) (α : M)
    {U : Set EuclN} (ho : IsOpen U) (hc : IsCompact (closure U)) (hs : closure U ⊆ Ω α) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ChartBilinearH1ComplData g α, MemWkp 2 2 D.uChart U ∧
      iteratedWeakSobolevNorm 2 2 D.uChart U ≤ ENNReal.ofReal C *
        (D.firstOrderNorm + eLpNorm D.fChart 2 ((chartPulledWeightedMeasure g α).restrict (Ω α))) := by
  obtain ⟨K, hK, hKΩ, c, hn, h⟩ := exists_hessian_estimate g α ho hc hs
  obtain ⟨b, hb, hf⟩ := eLpNorm_volume_restrict_le_euclideanChartMeasure g α hK hKΩ 2
  have hn' (i) : 0 ≤ ∑ j, c i j := Finset.sum_nonneg fun j _ => hn i j
  have hn'' : 0 ≤ ∑ i, ∑ j, c i j := Finset.sum_nonneg fun i _ => hn' i
  refine ⟨1 + (∑ i, ∑ j, c i j) * max 1 b, by positivity, fun D => ?_⟩
  choose H hH hd hbound using h D
  have hU := subset_closure.trans hs
  have hμ := Measure.restrict_mono_set (volume : Measure EuclN) (subset_closure (s := U))
  obtain ⟨hu, he⟩ := wkpNorm_two_of_weak_hessian (by norm_num : (1 : ℝ≥0∞) ≤ 2) ho
    ((memLp_volume_restrict_of_memLp_chartPulledWeightedMeasure (g := g) (α := α)
      D.u_chart_memLp_weighted hc hc.measurableSet hs).mono_measure hμ)
    (fun i => (D.weak_partial_locally_memLp i _ hc hs).mono_measure hμ)
    (fun i => DeGiorgi.HasWeakPartialDeriv.restrict ho hU (D.weak_partial_isWeakPartial i))
    hH hd
  refine ⟨hu, he.le.trans ?_⟩
  rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, add_mul, one_mul,
    ENNReal.ofReal_mul hn'', mul_assoc, ENNReal.ofReal_sum_of_nonneg (fun i _ => hn' i),
    Finset.sum_mul]
  refine add_le_add ((D.firstOrderNorm_mono hU).trans le_self_add)
    (Finset.sum_le_sum fun i _ => ?_)
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hn i j), Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => (hbound i j).trans ?_
  rw [ENNReal.ofReal_mul (hn i j)]
  refine mul_le_mul_of_nonneg_left ((sqrt_energy_le _ _ _).trans ?_) zero_le
  rw [mul_add]
  exact add_le_add
    ((D.firstOrderNorm_mono hKΩ).trans (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr
      (le_max_left _ _))))
    ((hf D.fChart).trans (mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (le_max_right _ _)) zero_le))

/-- Localization loses no norm. The interior estimate extends to the whole
chart when the solution vanishes almost everywhere off a compact subset. -/
theorem estimate_of_ae_zero_off (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hc : IsCompact K) (hs : K ⊆ Ω α) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ChartBilinearH1ComplData g α,
      D.uChart =ᵐ[volume.restrict (Ω α \ K)] 0 → MemWkp 2 2 D.uChart (Ω α) ∧
      iteratedWeakSobolevNorm 2 2 D.uChart (Ω α) ≤ ENNReal.ofReal C *
        (D.firstOrderNorm + eLpNorm D.fChart 2 ((chartPulledWeightedMeasure g α).restrict (Ω α))) := by
  have ho := chartTargetEuclid_isOpen (I := I) α
  obtain ⟨r, hr, hrΩ⟩ := hc.exists_cthickening_subset_open ho hs
  have hu : IsOpen (Metric.thickening r K) := Metric.isOpen_thickening
  have hK := Metric.self_subset_thickening hr K
  have hcl : closure (Metric.thickening r K) ⊆ Metric.cthickening r K :=
    closure_minimal (Metric.thickening_subset_cthickening _ _) Metric.isClosed_cthickening
  have hsub := subset_closure.trans (hcl.trans hrΩ)
  obtain ⟨C, hC, h⟩ := interior_estimate g α hu
    (hc.cthickening.of_isClosed_subset isClosed_closure hcl) (hcl.trans hrΩ)
  refine ⟨C, hC, fun D hz => ?_⟩
  obtain ⟨hm, hb⟩ := h D
  exact ⟨hm.extend_of_ae_zero_off (by norm_num) hu ho hsub hc.isClosed hK hz,
    (hm.norm_extend_of_ae_zero_off (by norm_num) hu ho hsub hc.isClosed hK hz).le.trans hb⟩

end ChartBilinearH1ComplData

/-- All orders and all unknowns supported in K share one second-order
estimate. Commuting a chosen gradient with a weak derivative changes
neither the equation nor its first-order norm. -/
theorem IteratedChartData.estimate (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hc : IsCompact K) (hs : K ⊆ Ω α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {u : EuclN → ℝ} {m : ℕ} (D : IteratedChartData g α u m),
      MemWkp (m + 1) 2 u (Ω α) → u =ᵐ[volume.restrict (Ω α \ K)] 0 →
      MemWkp 2 2 (iterWeakPartial 2 m D.directions u (Ω α)) (Ω α) ∧
      iteratedWeakSobolevNorm 2 2 (iterWeakPartial 2 m D.directions u (Ω α)) (Ω α) ≤
        ENNReal.ofReal C *
          (iteratedWeakSobolevNorm 1 2 (iterWeakPartial 2 m D.directions u (Ω α)) (Ω α) +
            eLpNorm D.diffChartForcing 2 ((chartPulledWeightedMeasure g α).restrict (Ω α))) := by
  obtain ⟨C, hC, h⟩ := ChartBilinearH1ComplData.estimate_of_ae_zero_off g α hc hs
  refine ⟨C, hC, fun {u} {m} D hu hz => ?_⟩
  have hzero := iterWeakPartial_ae_zero_on (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    ((chartTargetEuclid_isOpen (I := I) α).sdiff hc.isClosed) sdiff_subset hz D.directions
  have ht := h (D.toChartData hc hs hu hz) hzero
  rw [(D.toChartData hc hs hu hz).firstOrderNorm_eq] at ht
  · exact ht
  · intro i
    simpa only [IteratedChartData.toChartData, iterWeakPartial_succ, Fin.cons_zero, Fin.cons_succ]
      using hu.iterWeakPartial_chosen_ae (by norm_num) (chartTargetEuclid_isOpen (I := I) α)
        D.directions i

end Laplacian.ChartBilinearH1Compl
end Analysis
end DifferentialGeometry

end
