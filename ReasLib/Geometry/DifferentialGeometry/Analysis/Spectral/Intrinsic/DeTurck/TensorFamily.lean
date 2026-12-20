/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.PathIntegral
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RicciConnectionDifference.Pairing
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.JetIntegral

/-!
# Smooth families of tensor operators

Along a metric path the comparison endomorphism gives a smooth slot insertion.
This serves both the Ricci–DeTurck decomposition and its adjoint pairing.
-/

noncomputable section
open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped BigOperators Manifold ContDiff
namespace DifferentialGeometry
namespace PDE
namespace RicciFlow
namespace IntrinsicSpectral
open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_add_le
  riemannianFiberNormSq_nonneg riemannianFiberNormSq_sub_le)
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M]
  [sigmaCompactSpace : SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem operatorFieldComposition_permCoeff_zero
    (g : SmoothRiemannianMetric I M) {d : ℕ}
    (ρ : Equiv.Perm (Fin d)) (S : SmoothCcTensor g 0 d) :
    ccOperatorFieldComp (I := I) (M := M) g 0 d d
        (permCoeff (I := I) (M := M) g ρ) S =
      domDomCongrSection (I := I) g ρ S := by
  refine smoothCcTensor_ext_of_unitModel (I := I) (M := M) g fun x => ?_
  rw [domDomCongrSection_unitModel]
  rw [unitModel, operatorFieldComposition_toSection, ContinuousLinearMap.comp_apply]
  change Tensor0SSpace.toModel
      (slotPermCLM (I := I) ρ x
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace d I x from
          S.toSection x) (unitTensor (I := I) (M := M) x))) = _
  rw [slotPermCLM_apply, Tensor0SSpace.toModel_ofModel]
  rfl

def smoothCcTensorOfCovariantSection
    (g : SmoothRiemannianMetric I M) {s : ℕ}
    (Y : Cₛ^∞⟮I; Tensor0SModel s ℝ E,
      (fun x : M => Tensor0SSpace s I x)⟯) :
    SmoothCcTensor g 0 s where
  toSection :=
    MixedSection.fromMultilinearSection
      (𝕜 := ℝ) (F := E) (IB := I)
      (E := (TangentSpace I : M → Type _)) ∞ Y
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem smoothCcTensorOfCovariantSection_apply_unitTensor
    (g : SmoothRiemannianMetric I M) {s : ℕ}
    (Y : Cₛ^∞⟮I; Tensor0SModel s ℝ E,
      (fun x : M => Tensor0SSpace s I x)⟯) (x : M) :
    (smoothCcTensorOfCovariantSection (I := I) (M := M) g Y).toSection x
        (unitTensor (I := I) (M := M) x) = Y x := by
  have h := congrArg (fun Z => Z x)
    (MixedSection.toMultilinearSection_fromMultilinearSection
      (𝕜 := ℝ) (F := E) (IB := I)
      (E := (TangentSpace I : M → Type _)) ∞ Y)
  with_unfolding_all exact h

omit [CompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem metricComparisonEndomorphismField_path_jointContMDiffOn
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x) p.1
        (metricComparisonEndomorphismField (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hδ hδZ p.2) p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ) := by
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := E) (V₁ := fun x : M => TangentSpace I x)
    (F₂ := E) (V₂ := fun x : M => TangentSpace I x)
    (φ := fun p : M × ℝ =>
      metricComparisonEndomorphismField (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ p.2) p.1)
    (S := metricPerturbationPathDomain δ δ)
  intro Y
  have hY : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' E
        (E := fun x : M => TangentSpace I x) p.1 (Y p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ) :=
    Y.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have hflat : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SModel 1 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (E →L[ℝ] Tensor0SModel 1 ℝ E)
        (E := fun x : M => TangentSpace I x →L[ℝ] Tensor0SSpace 1 I x) p.1
        (g0FlatCLM (I := I) g p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ) :=
    (g0FlatField_contMDiff (I := I) g).comp_contMDiffOn contMDiffOn_fst
  have hflatY := ContMDiffOn.clm_bundle_apply
    (b := Prod.fst) hflat hY
  have hsharp :=
    inverseMetricSharpField_metricPerturbationPath_jointContMDiffOn
      (I := I) (M := M) g T 0 hδ hδZ
  have hout := ContMDiffOn.clm_bundle_apply
    (b := Prod.fst) hsharp hflatY
  refine hout.congr (fun p _ => ?_)
  rfl

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem _root_.DifferentialGeometry.Integral.L2.JointlySmoothCcTensorFamily.slotInsertComparison
    (g : SmoothRiemannianMetric I M) (d : ℕ)
    (T : SmoothCcTensor g 0 2) {δ : ℝ}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g
        (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily (I := I) g (d + 1) (d + 1)
      (metricPerturbationPathDomain δ δ)
      (fun t => slotInsertEndoCc (I := I) (M := M) g d
        (metricComparisonEndomorphismField (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hδ hδZ t))) := by
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SModel (d + 1) ℝ E)
    (V₁ := fun x : M => Tensor0SSpace (d + 1) I x)
    (F₂ := Tensor0SModel (d + 1) ℝ E)
    (V₂ := fun x : M => Tensor0SSpace (d + 1) I x)
    (φ := fun p : M × ℝ =>
      (show Tensor0SSpace (d + 1) I p.1 →L[ℝ]
          Tensor0SSpace (d + 1) I p.1 from
        (slotInsertEndoCc (I := I) (M := M) g d
          (metricComparisonEndomorphismField (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hδ hδZ p.2))).toSection p.1))
    (S := metricPerturbationPathDomain δ δ)
  intro Y
  have hY : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, Tensor0SModel (d + 1) ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel (d + 1) ℝ E)
        (E := fun x : M => Tensor0SSpace (d + 1) I x) p.1 (Y p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ) :=
    Y.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have hout := slotInsertEndo0Field_apply_jointContMDiffOn
    (I := I) (M := M) (d := d)
    (fun p : M × ℝ => metricComparisonEndomorphismField (I := I) (M := M) g
      (metricPerturbationPath (I := I) g T 0 hδ hδZ p.2) p.1)
    (metricComparisonEndomorphismField_path_jointContMDiffOn (I := I) (M := M) g T hδ hδZ)
    (fun p : M × ℝ => Y p.1) hY
  refine hout.congr (fun p _ => ?_)
  refine congrArg (fun z => TotalSpace.mk' (Tensor0SModel (d + 1) ℝ E)
    (E := fun x : M => Tensor0SSpace (d + 1) I x) p.1 z) ?_
  rw [slotInsertEndoCc_toSection]

end IntrinsicSpectral
end RicciFlow
end PDE
end DifferentialGeometry
