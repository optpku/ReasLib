/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.LaplacianDomain.Chart.CutoffSource
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.GradInner.CLM.ChartFormula
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.Multiplication.Families
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Operator.ChartCompletion
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Chart.SmoothDensity.StrictCutoffPushforwardBound
import ReasLib.Geometry.DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.Completeness.IteratedSobolevBanach

/-! # Sobolev estimates for the cutoff commutator -/

open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainChartData
open DifferentialGeometry.Analysis.Laplacian.LaplacianDomainSmoothMul
open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))


variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open GradInnerCLMChartFormula Sobolev.Euclidean

local notation "Ω" => chartTargetEuclid (I := I)
local notation "N" => Module.finrank ℝ E

variable (g : SmoothRiemannianMetric I M) (α : M)

/-- Localize once on a slightly larger set to keep all derivatives
away from the chart boundary. -/
private def localScalar (v : SmoothScalar g) : SmoothScalar g where
  toFun x := chartStrictCutoff (I := I) α x * v.toFun x
  smooth := (chartStrictCutoff_contMDiff (I := I) α).mul v.smooth

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [I.Boundaryless] in
private lemma localScalar_support (v : SmoothScalar g) :
    tsupport (localScalar g α v).toFun ⊆ (chartAt H α).source :=
  (tsupport_smul_subset_left (f := chartStrictCutoff (I := I) α)
    (g := v.toFun)).trans (chartStrictCutoff_tsupport_subset (I := I) α)

omit [NeZero (Module.finrank ℝ E)] in
private lemma residual_localScalar (v : SmoothScalar g) :
    chartCutoffResidual g α (smoothToH1Compl g v) =
      chartCutoffResidual g α (smoothToH1Compl g (localScalar g α v)) := by
  apply Lp.ext
  apply (ae_euclideanChartMeasure_iff g α).mpr
  refine (chartCutoffResidual_smooth g α v).trans <|
    Filter.EventuallyEq.trans ?_ (chartCutoffResidual_smooth g α (localScalar g α v)).symm
  apply Filter.EventuallyEq.of_eq
  apply congrArg (chartPushedRaw I α)
  funext x
  let ρ : C^∞⟮I, M; ℝ⟯ := chartAtlasPOU I M α
  by_cases hx : x ∈ tsupport (ρ : M → ℝ)
  · have he : (localScalar g α v).toFun =ᶠ[𝓝 x] v.toFun := by
      filter_upwards [(chartStrictCutoff_eventually_one_nhdsSet_tsupport_chartAtlasPOU
        (I := I) α).filter_mono (nhds_le_nhdsSet hx)] with y hy
      exact (congrArg (· * v.toFun y) hy).trans (one_mul _)
    have hd : gradFun g (localScalar g α v).toFun x = gradFun g v.toFun x := by
      unfold gradFun
      have hmd : mfderiv I 𝓘(ℝ, ℝ) (localScalar g α v).toFun x =
          mfderiv I 𝓘(ℝ, ℝ) v.toFun x := Filter.EventuallyEq.mfderiv_eq he
      rw [hmd]
    rw [hd, he.self_of_nhds]
  · have hg := gradFun_eq_zero_of_eventuallyEq_zero g
      (notMem_tsupport_iff_eventuallyEq.mp hx)
    have hl : laplacianOfChartPOU g α x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_laplacian_subset g ρ h))
    change -(2 * g.inner x (gradFun g ρ x) _) - _ * _ =
      -(2 * g.inner x (gradFun g ρ x) _) - _ * _
    rw [hg, hl]
    simp

omit [NeZero (Module.finrank ℝ E)] in
private theorem residual_formula (v : SmoothScalar g) :
    chartCutoffResidual g α (smoothToH1Compl g v) =ᵐ[volume.restrict (Ω α)]
      fun y => (-2) * chartFormulaRhsSmooth g α (chartAtlasPOU I M α)
          (localScalar g α v).toFun y -
        chartPushedRaw I α (laplacianOfChartPOU g α) y *
          chartPushedRaw I α (localScalar g α v).toFun y := by
  rw [residual_localScalar]
  refine (chartCutoffResidual_smooth g α (localScalar g α v)).trans ?_
  filter_upwards [ae_restrict_mem (chartTargetEuclid_isOpen (I := I) α).measurableSet] with y hy
  rw [← chartPushedRaw_gradInner_eq_rhs_pointwise g α (chartAtlasPOU I M α)
    (localScalar g α v) hy]
  simp only [chartPushedRaw_apply_of_mem (I := I) α _ hy, neg_mul]

private lemma localScalar_bound (k : ℕ) :
    HasWkpBound k 2 (Ω α) (tsupport (chartPushedRaw I α (chartStrictCutoff (I := I) α)))
      (fun _ => 1) (fun v : SmoothScalar g => wkpNormChart (I := I) k 2 v.toFun)
      (fun v => chartPushedRaw I α (localScalar g α v).toFun) := by
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hΩ := chartTargetEuclid_isOpen (I := I) α
  have hK := hasCompactSupport_chartPushedRaw (I := I)
    (chartStrictCutoff_tsupport_subset (I := I) α)
  refine HasWkpBound.of_bound hΩ hK ?_ ?_ ?_
  · intro v
    have hs := localScalar_support g α v
    exact MemWkp_of_smooth_compactSupport hΩ
      (contDiff_chartPushedRaw (I := I) (localScalar g α v).smooth hs)
      (hasCompactSupport_chartPushedRaw (I := I) hs)
      (tsupport_chartPushedRaw_subset_target (I := I) hs) hp k
  · intro v
    refine Eventually.of_forall fun x hx => ?_
    change chartPushedRaw I α (fun y => chartStrictCutoff (I := I) α y * v.toFun y) x = 0
    simp only [chartPushedRaw_mul, image_eq_zero_of_notMem_tsupport hx, zero_mul]
  · obtain ⟨C, hC, h⟩ := wkpNorm_chartPushedRaw_strictCutoff_mul_le g α k hp (by norm_num)
    exact ENNReal.HasPolynomialBound.of_uniform hC.le fun v =>
      h (memWkpChart_of_contMDiff_k hp k v.smooth)

/-- A first-order commutator bound in every Sobolev order. The same family
calculus used for eigenvector components handles all inverse metric entries
and first derivatives without separate coefficient extensions. -/
theorem chartCutoffResidual_smooth_estimate (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : SmoothScalar g,
      MemWkp m 2 (chartCutoffResidual g α (smoothToH1Compl g v)) (Ω α) ∧
      iteratedWeakSobolevNorm m 2 (chartCutoffResidual g α (smoothToH1Compl g v)) (Ω α) ≤
        ENNReal.ofReal C * wkpNormChart (I := I) (m + 1) 2 v.toFun := by
  have hp : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hΩ := chartTargetEuclid_isOpen (I := I) α
  have hs := chartStrictCutoff_tsupport_subset (I := I) α
  let K := tsupport (chartPushedRaw I α (chartStrictCutoff (I := I) α))
  have hK : IsCompact K := hasCompactSupport_chartPushedRaw (I := I) hs
  let A := fun v : SmoothScalar g => wkpNormChart (I := I) (m + 1) 2 v.toFun
  let P := HasWkpBound m 2 (Ω α) K (fun _ : SmoothScalar g => 1) A
  have hc := isClosedUnderSmoothLinearCombinations_wkp m hp (by norm_num) hΩ hK
    (tsupport_chartPushedRaw_subset_target (I := I) hs) (w := fun _ => 1)
    (fun _ => le_rfl) A
  have h := localScalar_bound g α (m + 1)
  have hd (i : Fin N) : P (fun v => partialDerivOnEuclid (I := I) α i
      (localScalar g α v).toFun) :=
    (h.chosenPartial hp hΩ hK.isClosed i).congr_ae hp hΩ fun v =>
      (partialDerivOnEuclid_ae_eq_chosenWeakPartial i (localScalar g α v).smooth
        (localScalar_support g α v) hp).symm
  let ρ : C^∞⟮I, M; ℝ⟯ := chartAtlasPOU I M α
  have hg : P (fun v => chartFormulaRhsSmooth g α ρ (localScalar g α v).toFun) := by
    unfold chartFormulaRhsSmooth
    exact hc.sum _ fun i => hc.sum _ fun j => hc.mul
      ((invGramOnEuclid_contDiffOn g α i j).mul
        (partialDerivOnEuclid_contDiffOn (I := I) α i ρ.contMDiff)) (hd j)
  have hl := hc.mul (contDiffOn_chartPushedRaw α (laplacianOfChartPOU g α).contMDiff.contMDiffOn)
    (h.le_order (Nat.le_succ _))
  have hf : P (fun v => (chartCutoffResidual g α (smoothToH1Compl g v) : EuclN → ℝ)) :=
    (hc.sub (hc.mul (contDiffOn_const (c := (-2 : ℝ))) hg) hl).congr_ae hp hΩ fun v =>
      (residual_formula g α v).symm
  obtain ⟨C, hC, hnorm⟩ := hf.2.2.uniform
  exact ⟨C, hC, fun v => ⟨hf.1 v, hnorm v⟩⟩

/-- Uniform cutoff estimates on the entire positive chart Sobolev scale. -/
theorem chartCutoffResidual_estimate (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : H1Compl g,
      MemWkpChart (I := I) (m + 1) 2 (H1ComplToLp g u : M → ℝ) →
      MemWkp m 2 (chartCutoffResidual g α u) (Ω α) ∧
        iteratedWeakSobolevNorm m 2 (chartCutoffResidual g α u) (Ω α) ≤
          ENNReal.ofReal C * wkpNormChart (I := I) (m + 1) 2 (H1ComplToLp g u : M → ℝ) := by
  obtain ⟨C, hC, h⟩ := chartCutoffResidual_smooth_estimate g α m
  refine ⟨C, hC, fun u hu => chartSobolev_bound_of_smooth g
    (chartTargetEuclid_isOpen (I := I) α) ?_ (chartCutoffResidual g α)
    ENNReal.ofReal_ne_top h hu⟩
  intro s hs
  exact (ae_euclideanChartMeasure_iff g α).mp hs

theorem laplacianDomain_source_memWkp {u : H1Compl g}
    (hu : u ∈ laplacianDomain g) {m : ℕ}
    (h₁ : MemWkpChart (I := I) (m + 1) 2 (H1ComplToLp g u : M → ℝ))
    (hf : MemWkpChart (I := I) m 2 (laplacianDomain.preimage g ⟨u, hu⟩ : M → ℝ)) :
    MemWkp m 2 (chartBilinearH1ComplDataOfLaplacianDomain g α hu).fChart (Ω α) := by
  obtain ⟨_, _, h⟩ := chartCutoffResidual_estimate g α m
  have hΩ := chartTargetEuclid_isOpen (I := I) α
  exact (MemWkp_congr_ae (by norm_num) hΩ (laplacianDomain_source_ae g hu α)).mpr
    ((hf α).add (by norm_num) hΩ (h u h₁).1)

end Laplacian
end Analysis
end DifferentialGeometry

end
