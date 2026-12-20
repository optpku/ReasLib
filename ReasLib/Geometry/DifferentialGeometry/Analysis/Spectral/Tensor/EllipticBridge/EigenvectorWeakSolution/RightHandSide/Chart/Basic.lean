/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.MeasureTheory.Function.LpSpace.SmoothLinearCombination
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.SmoothRepresentative.Approximation
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Component.L2Approximation
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.EnergyBound.WeightedIntegrability
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.VariationalIdentity.ChartTestDecoupling
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Cross.RightDivergence
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Tensor.TensorRSRiemannian
open DifferentialGeometry.TensorRSNabla
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Laplacian.MetricExtension hiding chartTargetEuclid
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

open DifferentialGeometry.Analysis.Spectral in
def eigenvectorChartComponentFun
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) : EuclN → ℝ :=
  fun y =>
    ((tensorL2ChartComponent (I := I) (M := M) g r s
        (tensorResolventEigenbasisVec (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M)
            g r s) i) α P₀ :
      Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
lemma eigenvectorChartComponentFun_ae_zero_off_chartCutoffSupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) :
    eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀
      =ᵐ[(volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α \
          chartCutoffSupport (I := I) (M := M) α)] (fun _ : EuclN => (0 : ℝ)) := by
  exact (ae_restrict_sdiff_iff (chartCutoffSupport_measurableSet (I := I) α)).mpr
    (tensorL2ChartComponent_ae_zero_off_chartCutoffSupport g r s
      (tensorResolventEigenbasisVec (tensorResolventL2_isCompactOperator g r s) i) α P₀)

open DifferentialGeometry.Analysis.Spectral in
def eigenvectorChartCrossLeftContraction
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) : EuclN → ℝ :=
  fun y => ∑ P : TensorCompIdx (E := E) r (s + 1),
    ∑ Q : TensorCompIdx (E := E) r (s + 1),
      (covChartMetricGram (I := I) (M := M) g r (s + 1) α P Q y *
          crossLeftTestCoeff (I := I) (M := M) g r s α P₀ Q y) *
        ((crossLeftLimitComponent (I := I) (M := M) g r s i α P :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y

open DifferentialGeometry.Analysis.Spectral in
def eigenvectorChartCrossRightContraction
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) : EuclN → ℝ :=
  fun y => ∑ P : TensorCompIdx (E := E) r s,
    ∑ Q : TensorCompIdx (E := E) r s,
      (covChartMetricGram (I := I) (M := M) g r s α P Q y *
          crossRightTestValueCoeff (I := I) (M := M) g r s α P₀ Q y) *
        ((crossRightLimitComponent (I := I) (M := M) g r s i α P :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) y

open DifferentialGeometry.Analysis.Spectral in
def eigenvectorChartWeightedDivergence
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) : EuclN → ℝ :=
  fun y => (1 / densityOnEuclid (I := I) g α y) *
    ∑ l : Fin (Module.finrank ℝ E),
      weightedGradCoeffDivLimit (I := I) (M := M) g r s i α P₀ l y

open DifferentialGeometry.Analysis.Spectral in
def eigenvectorChartCrossRightDivergence
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) : EuclN → ℝ :=
  fun y => (1 / densityOnEuclid (I := I) g α y) *
    crossRightGradCoeffDivLimit (I := I) (M := M) g r s i α P₀ y

open DifferentialGeometry.Analysis.Spectral in
def eigenvectorChartRHSNumerator
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) : EuclN → ℝ :=
  eigenvectorChartComponentFun (I := I) (M := M) g r s i α P₀ -
    eigenvectorChartCrossLeftContraction (I := I) (M := M) g r s i α P₀ +
    eigenvectorChartCrossRightContraction (I := I) (M := M) g r s i α P₀ -
    covPrincipalRotationCoeffLimit (I := I) (M := M) g r s i α P₀ -
    covLowerOrderRotationValueCoeffLimit (I := I) (M := M) g r s i α P₀ +
    eigenvectorChartWeightedDivergence (I := I) (M := M) g r s i α P₀ -
    eigenvectorChartCrossRightDivergence (I := I) (M := M) g r s i α P₀

open DifferentialGeometry.Analysis.Spectral in
noncomputable def eigenvectorChartRHS
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) : EuclN → ℝ :=
  fun y => (i.fst.val)⁻¹ *
    eigenvectorChartRHSNumerator (I := I) (M := M) g r s i α P₀ y

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] in
lemma eigenvectorChartRHS_eq_eigenvalue_inv_smul_numerator
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) :
    eigenvectorChartRHS (I := I) (M := M) g r s i α P₀ =
      (i.fst.val)⁻¹ •
        eigenvectorChartRHSNumerator (I := I) (M := M) g r s i α P₀ := by
  funext y
  simp only [eigenvectorChartRHS, Pi.smul_apply, smul_eq_mul]

section LinearCombinations

variable (g : SmoothRiemannianMetric I M) (r s : ℕ)
  {J : Type*} (idxOf : J → TensorEigenIdx (I := I) g r s)
  (α : M) (P₀ : TensorCompIdx (E := E) r s)
  {R : (J → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) → Prop}
  (hs : IsClosedUnderSmoothLinearCombinations (chartTargetEuclid (I := I) α) R)

include hs

omit [CompleteSpace E] in
theorem covPrincipalRotationCoeffLimit_of_smoothLinearCombination
    (hi : IsClosedUnderIndicator (chartCutoffSupport (I := I) α) R)
    (hp : ∀ P k, R (fun j => (partialLpLimit g r s (idxOf j) α P k : EuclN → ℝ))) :
    R (fun j => covPrincipalRotationCoeffLimit g r s (idxOf j) α P₀) := by
  unfold covPrincipalRotationCoeffLimit
  refine hs.sum _ fun P => hs.sum _ fun Q => hs.sum _ fun k => hs.sum _ fun l => ?_
  exact hs.indicator_mul hi (principalRotationFactor_contDiffOn g r s α P₀ P Q k l)
    (hp P k)

omit [CompleteSpace E] in
theorem covLowerOrderRotationValueCoeffLimit_of_smoothLinearCombination
    (hi : IsClosedUnderIndicator (chartCutoffSupport (I := I) α) R)
    (hp : ∀ P k, R (fun j => (partialLpLimit g r s (idxOf j) α P k : EuclN → ℝ)))
    (hc : ∀ P, R (fun j => (componentLpLimit g r s (idxOf j) α P : EuclN → ℝ))) :
    R (fun j => covLowerOrderRotationValueCoeffLimit g r s (idxOf j) α P₀) := by
  unfold covLowerOrderRotationValueCoeffLimit
  refine hs.add ?_ ?_
  · refine hs.sum _ fun P => hs.sum _ fun Q => hs.sum _ fun k => hs.sum _ fun l => ?_
    exact hs.indicator_mul hi (valuePartialFactor_contDiffOn g r s α P₀ P Q k l)
      (hp P k)
  · refine hs.sum _ fun P => hs.sum _ fun Q => hs.sum _ fun k => hs.sum _ fun l =>
      hs.sum _ fun p => ?_
    exact hs.indicator_mul hi (valueComponentFactor_contDiffOn g r s α P₀ P Q k l p)
      (hc p)

omit [CompleteSpace E] in
theorem weightedGradCoeffDivLimit_of_smoothLinearCombination
    (hi : IsClosedUnderIndicator (chartCutoffSupport (I := I) α) R)
    (hp : ∀ P k, R (fun j => (partialLpLimit g r s (idxOf j) α P k : EuclN → ℝ)))
    (hc : ∀ P, R (fun j => (componentLpLimit g r s (idxOf j) α P : EuclN → ℝ)))
    (l : Fin (Module.finrank ℝ E)) :
    R (fun j => weightedGradCoeffDivLimit g r s (idxOf j) α P₀ l) := by
  unfold weightedGradCoeffDivLimit
  refine hs.add ?_ ?_
  · refine hs.sum _ fun P => hs.sum _ fun Q => hs.sum _ fun k => hs.sum _ fun p => ?_
    exact hs.indicator_mul hi
      (euclidPartial_weightedGradFactor_contDiffOn g r s α P₀ l P Q k p)
      (hc p)
  · refine hs.sum _ fun P => hs.sum _ fun Q => hs.sum _ fun k => hs.sum _ fun p => ?_
    exact hs.indicator_mul hi (weightedGradFactor_contDiffOn g r s α P₀ l P Q k p)
      (hp p l)

omit [CompleteSpace E] in
theorem crossRightGradCoeffDivLimit_of_smoothLinearCombination
    (hr : ∀ P, R (fun j => (crossRightLimitComponent g r s (idxOf j) α P : EuclN → ℝ)))
    (hd : ∀ P k, R (fun j => (cutoffPartialLpLimit g r s (idxOf j) α P k : EuclN → ℝ))) :
    R (fun j => crossRightGradCoeffDivLimit g r s (idxOf j) α P₀) := by
  let Ω := chartTargetEuclid (I := I) α
  let S := chartCutoffSupport (I := I) α
  have hi : ∀ {a : EuclN → ℝ}, ContDiffOn ℝ ∞ a Ω → (∀ x ∉ S, a x = 0) →
      ContDiffOn ℝ ∞ (S.indicator a) Ω := by
    intro a ha hz
    have he : S.indicator a = a := by
      funext x
      by_cases hx : x ∈ S
      · exact Set.indicator_of_mem hx _
      · exact (Set.indicator_of_notMem hx _).trans (hz x hx).symm
    rwa [he]
  unfold crossRightGradCoeffDivLimit
  refine hs.add ?_ ?_
  · refine hs.sum _ fun l => hs.sum _ fun P => hs.sum _ fun Q => ?_
    refine hs.mul (hi (euclidPartial_crossRightDivFactor_contDiffOn g r s α P₀ l P Q)
      (fun _ hx => euclidPartial_crossRightDivFactor_eq_zero_off_chartCutoffSupport
        g r s α P₀ l P Q hx)) ?_
    exact hr P
  · refine hs.sum _ fun l => hs.sum _ fun P => hs.sum _ fun Q => ?_
    refine hs.mul (hi (crossRightDivFactor_contDiffOn g r s α P₀ l P Q)
      (fun _ hx => crossRightDivFactor_eq_zero_off_chartCutoffSupport g r s α P₀ l P Q hx)) ?_
    exact hd P l

omit [CompleteSpace E] in
theorem eigenvectorChartCrossLeftContraction_of_smoothLinearCombination
    (hl : ∀ P, R (fun j => (crossLeftLimitComponent g r s (idxOf j) α P : EuclN → ℝ))) :
    R (fun j => eigenvectorChartCrossLeftContraction g r s (idxOf j) α P₀) := by
  unfold eigenvectorChartCrossLeftContraction
  refine hs.sum _ fun P => hs.sum _ fun Q => ?_
  exact hs.mul ((covChartMetricGram_contDiffOn g r (s + 1) α P Q).mul
    (crossLeftTestCoeff_contDiffOn g r s α P₀ Q)) (hl P)

omit [CompleteSpace E] in
theorem eigenvectorChartCrossRightContraction_of_smoothLinearCombination
    (hr : ∀ P, R (fun j => (crossRightLimitComponent g r s (idxOf j) α P : EuclN → ℝ))) :
    R (fun j => eigenvectorChartCrossRightContraction g r s (idxOf j) α P₀) := by
  unfold eigenvectorChartCrossRightContraction
  refine hs.sum _ fun P => hs.sum _ fun Q => ?_
  exact hs.mul ((covChartMetricGram_contDiffOn g r s α P Q).mul
    (crossRightTestValueCoeff_contDiffOn g r s α P₀ Q)) (hr P)

omit [CompleteSpace E] in
theorem eigenvectorChartWeightedDivergence_of_smoothLinearCombination
    (hw : ∀ l, R (fun j => weightedGradCoeffDivLimit g r s (idxOf j) α P₀ l)) :
    R (fun j => eigenvectorChartWeightedDivergence g r s (idxOf j) α P₀) :=
  hs.mul (one_div_densityOnEuclid_contDiffOn g α) (hs.sum _ hw)

omit [CompleteSpace E] in
theorem eigenvectorChartCrossRightDivergence_of_smoothLinearCombination
    (hd : R (fun j => crossRightGradCoeffDivLimit g r s (idxOf j) α P₀)) :
    R (fun j => eigenvectorChartCrossRightDivergence g r s (idxOf j) α P₀) :=
  hs.mul (one_div_densityOnEuclid_contDiffOn g α) hd

omit [CompleteSpace E] in
/-- The seven terms of the undifferentiated equation. The same expression
governs regularity, weighted integrability and uniform norm estimates. -/
theorem eigenvectorChartRHSNumerator_of_smoothLinearCombination
    (hu : R (fun j => eigenvectorChartComponentFun g r s (idxOf j) α P₀))
    (hl : ∀ P, R (fun j => (crossLeftLimitComponent g r s (idxOf j) α P : EuclN → ℝ)))
    (hr : ∀ P, R (fun j => (crossRightLimitComponent g r s (idxOf j) α P : EuclN → ℝ)))
    (hp : R (fun j => covPrincipalRotationCoeffLimit g r s (idxOf j) α P₀))
    (hc : R (fun j => covLowerOrderRotationValueCoeffLimit g r s (idxOf j) α P₀))
    (hw : ∀ l, R (fun j => weightedGradCoeffDivLimit g r s (idxOf j) α P₀ l))
    (hd : R (fun j => crossRightGradCoeffDivLimit g r s (idxOf j) α P₀)) :
    R (fun j => eigenvectorChartRHSNumerator g r s (idxOf j) α P₀) := by
  unfold eigenvectorChartRHSNumerator
  exact hs.sub (hs.add (hs.sub (hs.sub (hs.add (hs.sub hu
    (eigenvectorChartCrossLeftContraction_of_smoothLinearCombination g r s idxOf α P₀ hs hl))
    (eigenvectorChartCrossRightContraction_of_smoothLinearCombination g r s idxOf α P₀ hs hr)) hp) hc)
    (eigenvectorChartWeightedDivergence_of_smoothLinearCombination g r s idxOf α P₀ hs hw))
    (eigenvectorChartCrossRightDivergence_of_smoothLinearCombination g r s idxOf α P₀ hs hd)

end LinearCombinations

omit [CompleteSpace E] in
lemma crossRightGradCoeffDivLimit_eq_zero_off_chartCutoffSupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s)
    {y : EuclN} (hy : y ∉ chartCutoffSupport (I := I) (M := M) α) :
    crossRightGradCoeffDivLimit (I := I) (M := M)
        g r s i α P₀ y = 0 := by
  classical
  rw [crossRightGradCoeffDivLimit,
    Finset.sum_eq_zero (fun l _ => Finset.sum_eq_zero (fun P _ =>
      Finset.sum_eq_zero (fun Q _ => by
        rw [Set.indicator_of_notMem hy, zero_mul]))),
    Finset.sum_eq_zero (fun l _ => Finset.sum_eq_zero (fun P _ =>
      Finset.sum_eq_zero (fun Q _ => by
        rw [Set.indicator_of_notMem hy, zero_mul]))),
    add_zero]

omit [CompleteSpace E] in
private lemma crossRightGradCoeffDivLimit_memLp_weighted
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) :
    MemLp (crossRightGradCoeffDivLimit (I := I) (M := M)
        g r s i α P₀) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  classical
  have h_plain : MemLp (crossRightGradCoeffDivLimit (I := I) (M := M)
      g r s i α P₀) 2
      ((volume : Measure EuclN).restrict
        (chartTargetEuclid (I := I) (M := M) α)) :=
    crossRightGradCoeffDivLimit_memLp (I := I) (M := M)
      g r s i α P₀
  exact memLp_chartPulledWeightedMeasure_of_memLp_volume_of_ae_zero_off_compact
    (I := I) (M := M) g α
    (chartCutoffSupport_isCompact (I := I) (M := M) α)
    (chartCutoffSupport_measurableSet (I := I) (M := M) α)
    (chartCutoffSupport_subset_target (I := I) (M := M) α)
    (Filter.Eventually.of_forall (fun y hy =>
      crossRightGradCoeffDivLimit_eq_zero_off_chartCutoffSupport
        (I := I) (M := M) g r s i α P₀ hy))
    h_plain

open DifferentialGeometry.Analysis.Spectral in
omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma crossLeftTestCoeff_eq_zero_off_chartCutoffSupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : TensorCompIdx (E := E) r s) (Q : TensorCompIdx (E := E) r (s + 1))
    {y : EuclN} (hy : y ∉ chartCutoffSupport (I := I) (M := M) α) :
    crossLeftTestCoeff (I := I) (M := M) g r s α P₀ Q y = 0 := by
  rw [crossLeftTestCoeff_def,
    euclidPartial_chartPushedRaw_pou_eq_zero_off_chartCutoffSupport
      (I := I) (M := M) α (Q.2 0) hy, zero_mul]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma gradChartCoeffEuclid_pou_eq_zero_off_chartCutoffSupport
    (g : SmoothRiemannianMetric I M) (α : M)
    (m : Fin (Module.finrank ℝ E))
    {y : EuclN} (hy : y ∉ chartCutoffSupport (I := I) (M := M) α) :
    gradChartCoeffEuclid (I := I) (M := M) g α
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) m y = 0 := by
  classical
  rw [gradChartCoeffEuclid]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [euclidPartial_chartPushedRaw_pou_eq_zero_off_chartCutoffSupport
    (I := I) (M := M) α j hy, mul_zero]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
lemma crossRightTestValueCoeff_eq_zero_off_chartCutoffSupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (P₀ : TensorCompIdx (E := E) r s) (Q : TensorCompIdx (E := E) r s)
    {y : EuclN} (hy : y ∉ chartCutoffSupport (I := I) (M := M) α) :
    crossRightTestValueCoeff (I := I) (M := M) g r s α P₀ Q y = 0 := by
  classical
  rw [crossRightTestValueCoeff_def]
  refine Finset.sum_eq_zero (fun m _ => ?_)
  rw [gradChartCoeffEuclid_pou_eq_zero_off_chartCutoffSupport
    (I := I) (M := M) g α m hy, zero_mul]

omit [CompleteSpace E] in
lemma eigenvectorChartRHSNumerator_ae_zero_off_chartCutoffSupport
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (i : TensorEigenIdx (I := I) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) :
    ∀ᵐ y ∂chartLebesgueMeasure (I := I) α, y ∉ chartCutoffSupport (I := I) α →
      eigenvectorChartRHSNumerator g r s i α P₀ y = 0 := by
  filter_upwards [tensorL2ChartComponent_ae_zero_off_chartCutoffSupport g r s
    (tensorResolventEigenbasisVec (tensorResolventL2_isCompactOperator g r s) i)
    α P₀] with y h
  intro hy
  have hu : eigenvectorChartComponentFun g r s i α P₀ y = 0 := h hy
  have hl := fun Q => crossLeftTestCoeff_eq_zero_off_chartCutoffSupport g r s α P₀ Q hy
  have hr := fun Q => crossRightTestValueCoeff_eq_zero_off_chartCutoffSupport g r s α P₀ Q hy
  have hw := fun l => weightedGradCoeffDivLimit_eq_zero_off_chartCutoffSupport g r s i α P₀ l hy
  simp only [eigenvectorChartRHSNumerator, eigenvectorChartCrossLeftContraction,
    eigenvectorChartCrossRightContraction, eigenvectorChartWeightedDivergence,
    eigenvectorChartCrossRightDivergence, Pi.add_apply, Pi.sub_apply, hu, hl, hr, hw,
    covPrincipalRotationCoeffLimit_eq_zero_off_chartCutoffSupport g r s i α P₀ hy,
    covLowerOrderRotationValueCoeffLimit_eq_zero_off_chartCutoffSupport g r s i α P₀ hy,
    crossRightGradCoeffDivLimit_eq_zero_off_chartCutoffSupport g r s i α P₀ hy,
    mul_zero, zero_mul, Finset.sum_const_zero, add_zero, sub_zero]

omit [CompleteSpace E] in
lemma eigenvectorChartRHSNumerator_ae_zero_off_chartCutoffSupport_weighted
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (i : TensorEigenIdx (I := I) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) :
    ∀ᵐ y ∂(chartPulledWeightedMeasure (I := I) g α).restrict (chartTargetEuclid (I := I) α),
      y ∉ chartCutoffSupport (I := I) α → eigenvectorChartRHSNumerator g r s i α P₀ y = 0 :=
  (chartPulledWeightedMeasure_restrict_absolutelyContinuous g α).ae_le
    (eigenvectorChartRHSNumerator_ae_zero_off_chartCutoffSupport g r s i α P₀)

omit [CompleteSpace E] in
theorem eigenvectorChartRHS_memLp_weighted
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P₀ : TensorCompIdx (E := E) r s) :
    MemLp (eigenvectorChartRHS (I := I) (M := M) g r s i α P₀) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)) := by
  let μ := (chartPulledWeightedMeasure (I := I) g α).restrict (chartTargetEuclid (I := I) α)
  have hm := chartCutoffSupport_measurableSet (I := I) α
  have hs := IsClosedUnderSmoothLinearCombinations.memLp (J := Unit) μ
    (chartCutoffSupport_isCompact (I := I) α) hm (chartCutoffSupport_subset_target (I := I) α) 2
  have h := eigenvectorChartRHSNumerator_of_smoothLinearCombination g r s (fun _ : Unit => i)
    α P₀ hs
    (fun _ => (tensorL2ChartComponent_memLp_weighted g r s
      (tensorResolventEigenbasisVec (tensorResolventL2_isCompactOperator g r s) i)
      α P₀).restrict _)
    (fun P _ => (crossLeftLimitComponent_memLp_weighted g r s i α P).restrict _)
    (fun P _ => (crossRightLimitComponent_memLp_weighted g r s i α P).restrict _)
    (fun _ => (covPrincipalRotationCoeffLimit_memLp_weighted g r s i α P₀).restrict _)
    (fun _ => (covLowerOrderRotationValueCoeffLimit_memLp_weighted g r s i α P₀).restrict _)
    (fun l _ => (weightedGradCoeffDivLimit_memLp_weighted g r s i α P₀ l).restrict _)
    (fun _ => (crossRightGradCoeffDivLimit_memLp_weighted g r s i α P₀).restrict _)
  exact ((h ()).of_restrict_of_ae_zero_off hm.nullMeasurableSet
    (eigenvectorChartRHSNumerator_ae_zero_off_chartCutoffSupport_weighted g r s i α P₀)).const_smul
      (i.fst.val)⁻¹

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
