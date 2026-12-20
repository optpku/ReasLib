/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.FiberOperators
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Tensor0SBundle
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff Matrix

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M]

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral (deTurckVectorFieldCovariantDerivativeEndomorphism deTurckVectorFieldCovariantDerivativeEndomorphism_apply deTurckVectorFieldCovariantDerivativeEndomorphism_homSection_contMDiff deTurckVFCovDeriv connectionDifferenceOp_homSection_contMDiff metricConnectionDifferenceLoweredFib metricConnectionDifferenceLoweredFib_toModel metricConnectionDifferenceLoweredFib_contMDiff)
open DifferentialGeometry.Analysis.Spectral.DeTurck
  (cometricDoubleTraceFib cometricDoubleTraceFib_toModel cometricDoubleTraceFib_contMDiff)

open LieCorrectionZeroFiberOperators

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral (deTurckVF_metricPerturbationPath_jointContMDiffOn metricConnectionDifferenceLowered_selfFam_jointContMDiffOn metricConnectionDifferenceLowered_bgFam_jointContMDiffOn jointTensor0SProd_local deTurckVectorFieldCovariantDerivativeEndomorphism_metricPerturbationPath_jointContMDiffOn deTurckLieCoeffField deTurckLieCoeffField_metricPerturbationPath_jointSmooth )
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
  (inverseMetricSharpField_metricPerturbationPath_jointContMDiffOn
  cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn)
open DifferentialGeometry.Integral.L2 (SmoothCcTensor)

section LieCorrectionZeroJoint

variable (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
variable {δ δ' : ℝ}

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem lieCorrectionZero_toModel_g0Flat (g : SmoothRiemannianMetric I M) (x : M)
    (w t : TangentSpace I x) :
    Tensor0SSpace.toModel
        (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.g0FlatCLM (I := I) g x w)
        (Fin.cons t (fun i => Fin.elim0 i)) = g.inner x w t := by
  have h1 : Tensor0SSpace.toModel
      (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.g0FlatCLM (I := I) g x w)
      (Fin.cons t (fun i => Fin.elim0 i)) =
      (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.g0FlatCLM (I := I) g x w)
        (fun _ : Fin 1 => t) := by
    change (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.g0FlatCLM (I := I) g x w)
      (Fin.cons t (fun i => Fin.elim0 i)) = _
    congr 1
    funext j
    refine Fin.cases rfl (fun j => j.elim0) j
  rw [h1, ← Tensor0SBundle.cotangentToDual_apply (I := I) (x := x) _ t]
  exact DifferentialGeometry.Analysis.Sobolev.TensorHilbert.cotangentToDual_g0FlatCLM
    (I := I) g x w t

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem lieCorrectionZero_connectionDifferenceVF_apply_jointContMDiffOn
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (gP : SmoothRiemannianMetric I M)
    (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) p.1
        (PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1
          ((PDE.DeTurck.deTurckVF (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) gP :
              Π b : M, TangentSpace I b) p.1) (Z p.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ') := by
  classical
  have hM := metricConnectionDifferenceLowered_selfFam_jointContMDiffOn (I := I) g₀ T T' hδ hδ'
  have hW := deTurckVF_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ' gP
  have hι1 := interiorProductField_jointContMDiffOn_vecJoint (I := I) (s := 2)
    (S := metricPerturbationPathDomain δ δ')
    (X := fun p : M × ℝ => (PDE.DeTurck.deTurckVF (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) gP : Π b : M, TangentSpace I b) p.1) hW
    (α := fun p : M × ℝ => metricConnectionDifferenceLoweredFib (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1) hM
  have hZjoint : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) p.1 (Z p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ') :=
    Z.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have hι2 := interiorProductField_jointContMDiffOn_vecJoint (I := I) (s := 1)
    (S := metricPerturbationPathDomain δ δ')
    (X := fun p : M × ℝ => Z p.1) hZjoint
    (α := fun p : M × ℝ => Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) 2 p.1
      ((PDE.DeTurck.deTurckVF (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) gP : Π b : M, TangentSpace I b) p.1)
      (metricConnectionDifferenceLoweredFib (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1)) hι1
  have hsharp := ContMDiffOn.clm_bundle_apply (b := Prod.fst)
    (inverseMetricSharpField_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ') hι2
  refine hsharp.congr (fun p hp => ?_)
  refine congrArg (fun t => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) p.1 t) ?_
  have hform : Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) 1 p.1 (Z p.1)
      (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) 2 p.1
        ((PDE.DeTurck.deTurckVF (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) gP : Π b : M, TangentSpace I b) p.1)
        (metricConnectionDifferenceLoweredFib (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1)) =
      DifferentialGeometry.Analysis.Sobolev.TensorHilbert.g0FlatCLM (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1
        (PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1
          ((PDE.DeTurck.deTurckVF (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) gP :
              Π b : M, TangentSpace I b) p.1) (Z p.1)) := by
    apply Tensor0SSpace.toModel_injective
    apply ContinuousMultilinearMap.ext
    intro m
    have hm : m = Fin.cons (m 0) (fun i => Fin.elim0 i) := by
      funext j
      refine Fin.cases rfl (fun j => j.elim0) j
    have e1 : Tensor0SSpace.toModel
        (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) 1 p.1 (Z p.1)
          (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) 2 p.1
            ((PDE.DeTurck.deTurckVF (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) gP :
                Π b : M, TangentSpace I b) p.1)
            (metricConnectionDifferenceLoweredFib (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1))) m =
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2).inner p.1
          (PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1
            ((PDE.DeTurck.deTurckVF (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) gP :
                Π b : M, TangentSpace I b) p.1) (Z p.1)) (m 0) := by
      change Tensor0SSpace.toModel
        (metricConnectionDifferenceLoweredFib (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1)
        (Fin.cons ((PDE.DeTurck.deTurckVF (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) gP :
              Π b : M, TangentSpace I b) p.1)
          (Fin.cons (Z p.1) m)) = _
      rw [metricConnectionDifferenceLoweredFib_toModel]
      rfl
    have e2 : Tensor0SSpace.toModel
        (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.g0FlatCLM (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1
          (PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1
            ((PDE.DeTurck.deTurckVF (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) gP :
                Π b : M, TangentSpace I b) p.1) (Z p.1))) m =
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2).inner p.1
          (PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1
            ((PDE.DeTurck.deTurckVF (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) gP :
                Π b : M, TangentSpace I b) p.1) (Z p.1)) (m 0) := by
      refine Eq.trans (congrArg (Tensor0SSpace.toModel
        (DifferentialGeometry.Analysis.Sobolev.TensorHilbert.g0FlatCLM (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1
          (PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1
            ((PDE.DeTurck.deTurckVF (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) gP :
                Π b : M, TangentSpace I b) p.1) (Z p.1)))) hm) ?_
      exact lieCorrectionZero_toModel_g0Flat (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) p.1 _ (m 0)
    exact e1.trans e2.symm
  rw [hform, DifferentialGeometry.Analysis.Sobolev.TensorHilbert.inverseMetricSharpFib_g0FlatCLM]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem lieCorrectionZero_connectionDifferenceVFEndo_jointContMDiffOn
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (gP : SmoothRiemannianMetric I M) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M => TangentSpace I z →L[ℝ] TangentSpace I z) p.1
        (PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1
          ((PDE.DeTurck.deTurckVF (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) gP :
              Π b : M, TangentSpace I b) p.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ') := by
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := E) (V₁ := fun x : M => TangentSpace I x)
    (F₂ := E) (V₂ := fun x : M => TangentSpace I x)
    (φ := fun p : M × ℝ =>
      PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g₀ p.1
        ((PDE.DeTurck.deTurckVF (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) gP :
            Π b : M, TangentSpace I b) p.1))
    (S := metricPerturbationPathDomain δ δ')
  intro Z
  exact lieCorrectionZero_connectionDifferenceVF_apply_jointContMDiffOn (I := I) g₀ T T' hδ hδ' gP Z

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem lieCorrectionZeroNEndo_metricPerturbationPath_jointContMDiffOn
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (g_bg : SmoothRiemannianMetric I M) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M => TangentSpace I z →L[ℝ] TangentSpace I z) p.1
        (lieCorrectionZeroNEndo (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) g_bg p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ') := by
  have hBV := lieCorrectionZero_connectionDifferenceVFEndo_jointContMDiffOn (I := I) g₀ T T' hδ hδ' g₀
  have hBW := lieCorrectionZero_connectionDifferenceVFEndo_jointContMDiffOn (I := I) g₀ T T' hδ hδ' g_bg
  have hW := deTurckVectorFieldCovariantDerivativeEndomorphism_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ' g₀
  have hsub1 := ContMDiffOn.sub_bundle (b := Prod.fst) hBV hBW
  have hsub2 := ContMDiffOn.sub_bundle (b := Prod.fst) hsub1 hW
  refine hsub2.congr (fun p _ => ?_)
  rfl

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem lieCorrectionZeroTraceStepFam_jointContMDiffOn (p : ℕ) (σ : Equiv.Perm (Fin (p + 2)))
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (Z : ∀ pp : M × ℝ, Tensor0SSpace (p + 2) I pp.1)
    (hZ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel (p + 2) ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel (p + 2) ℝ E)
        (E := fun z : M => Tensor0SSpace (p + 2) I z) pp.1 (Z pp))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ')) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel p ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel p ℝ E)
        (E := fun z : M => Tensor0SSpace p I z) pp.1
        (lieCorrectionZeroTraceStep (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) p σ pp.1 (Z pp)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ') := by
  have hddc := domDomCongrField_jointContMDiffOn (I := I) σ
    (S := metricPerturbationPathDomain δ δ') Z hZ
  have htr := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn (I := I) (p := p)
    g₀ T T' hδ hδ' _ hddc
  refine htr.congr (fun pp _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel p ℝ E)
    (E := fun z : M => Tensor0SSpace p I z) pp.1 t) ?_
  rw [lieCorrectionZeroTraceStep, ContinuousLinearMap.comp_apply, DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.reindexContinuousLinearMap_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
private theorem lieCorrectionZeroTraceStepFixed_jointContMDiffOn (g : SmoothRiemannianMetric I M)
    (p : ℕ) (σ : Equiv.Perm (Fin (p + 2))) {S : Set ℝ}
    (Z : ∀ pp : M × ℝ, Tensor0SSpace (p + 2) I pp.1)
    (hZ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel (p + 2) ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel (p + 2) ℝ E)
        (E := fun z : M => Tensor0SSpace (p + 2) I z) pp.1 (Z pp))
      ((Set.univ : Set M) ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel p ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel p ℝ E)
        (E := fun z : M => Tensor0SSpace p I z) pp.1
        (lieCorrectionZeroTraceStep (I := I) g p σ pp.1 (Z pp)))
      ((Set.univ : Set M) ×ˢ S) := by
  have hddcJ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel (p + 2) ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel (p + 2) ℝ E)
        (E := fun z : M => Tensor0SSpace (p + 2) I z) pp.1
        (Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := pp.1)
          (ContinuousMultilinearMap.domDomCongr σ (Tensor0SSpace.toModel (Z pp)))))
      ((Set.univ : Set M) ×ˢ S) :=
    domDomCongrField_jointContMDiffOn (I := I) σ (S := S) Z hZ
  have hhom : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel (p + 2) p ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (TensorRSModel (p + 2) p ℝ E)
        (E := fun z : M => TensorRSSpace (p + 2) p I z) pp.1
        (cometricDoubleTraceFib (I := I) g p pp.1))
      ((Set.univ : Set M) ×ˢ S) :=
    (cometricDoubleTraceFib_contMDiff (I := I) g p).comp_contMDiffOn contMDiffOn_fst
  have happ := ContMDiffOn.clm_bundle_apply (b := Prod.fst) hhom hddcJ
  refine happ.congr (fun pp _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel p ℝ E)
    (E := fun z : M => Tensor0SSpace p I z) pp.1 t) ?_
  rw [lieCorrectionZeroTraceStep, ContinuousLinearMap.comp_apply, DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.reindexContinuousLinearMap_apply]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem lieCorrectionZeroInsertionFib_apply_jointContMDiffOn
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (g_bg : SmoothRiemannianMetric I M)
    (Y : Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun x : M => Tensor0SSpace 2 I x⟯) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) pp.1
        (lieCorrectionZeroInsertionFib (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g_bg pp.1
          (Y pp.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ') := by
  classical
  have hΛ := lieCorrectionZeroNEndo_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ' g_bg
  have hY : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) pp.1 (Y pp.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ') :=
    Y.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have h0 := slotInsertEndo0Field_apply_jointContMDiffOn (I := I) (M := M) (d := 1)
    (S := metricPerturbationPathDomain δ δ')
    (Λ := fun pp : M × ℝ =>
      lieCorrectionZeroNEndo (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g_bg pp.1) hΛ
    (A := fun pp : M × ℝ => Y pp.1) hY
  have h1 := slotInsertEndo1Field_apply_jointContMDiffOn (I := I) (M := M) (d := 0)
    (S := metricPerturbationPathDomain δ δ')
    (Λ := fun pp : M × ℝ =>
      lieCorrectionZeroNEndo (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g_bg pp.1) hΛ
    (A := fun pp : M × ℝ => Y pp.1) hY
  have hsum := ContMDiffOn.add_bundle (b := Prod.fst) h0 h1
  refine hsum.congr (fun pp _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
    (E := fun z : M => Tensor0SSpace 2 I z) pp.1 t) ?_
  rw [lieCorrectionZeroInsertionFib, add_apply]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem lieCorrectionZeroVBFib_apply_jointContMDiffOn
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (Y : Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun x : M => Tensor0SSpace 2 I x⟯) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) pp.1
        (lieCorrectionZeroVBFib (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) pp.1 (Y pp.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ') := by
  classical
  have hY : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) pp.1 (Y pp.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ') :=
    Y.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have hVF := deTurckVF_metricPerturbationPath_jointContMDiffOn (I := I) g₀ T T' hδ hδ' g₀
  have hip := interiorProductField_jointContMDiffOn_vecJoint (I := I) (s := 1)
    (S := metricPerturbationPathDomain δ δ')
    (X := fun pp : M × ℝ => (PDE.DeTurck.deTurckVF (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g₀ : Π b : M, TangentSpace I b) pp.1) hVF
    (α := fun pp : M × ℝ => Y pp.1) hY
  have hLB := metricConnectionDifferenceLowered_selfFam_jointContMDiffOn (I := I) g₀ T T' hδ hδ'
  have hprod := jointTensor0SProd_local (I := I) (p := 1) (q := 3)
    (S := metricPerturbationPathDomain δ δ')
    (fun pp : M × ℝ => Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) 1 pp.1
      ((PDE.DeTurck.deTurckVF (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g₀ : Π b : M, TangentSpace I b) pp.1)
      (Y pp.1))
    (fun pp : M × ℝ => metricConnectionDifferenceLoweredFib (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g₀ pp.1)
    hip hLB
  have hprod' : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 4 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 4 ℝ E)
        (E := fun z : M => Tensor0SSpace 4 I z) pp.1
        (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) pp.1
          (metricConnectionDifferenceLoweredFib (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g₀ pp.1)
          (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) 1 pp.1
            ((PDE.DeTurck.deTurckVF (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g₀ :
                Π b : M, TangentSpace I b) pp.1) (Y pp.1))))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ') := by
    refine hprod.congr (fun pp _ => ?_)
    refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 4 ℝ E)
      (E := fun z : M => Tensor0SSpace 4 I z) pp.1 t) ?_
    rw [DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap_apply]
  have htr := lieCorrectionZeroTraceStepFam_jointContMDiffOn (I := I) g₀ T T' 2 lieCorrectionZeroVectorBundleTracePermutation hδ hδ' _
    hprod'
  have hs := ContMDiffOn.smul_bundle (b := Prod.fst) (f := fun _ => (2 : ℝ)) contMDiffOn_const htr
  refine hs.congr (fun pp _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
    (E := fun z : M => Tensor0SSpace 2 I z) pp.1 t) ?_
  rw [lieCorrectionZeroVBFib]
  rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem lieCorrectionZeroMixedConnectionHalfFib_apply_jointContMDiffOn
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (g_bg : SmoothRiemannianMetric I M)
    (Y : Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun x : M => Tensor0SSpace 2 I x⟯) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) pp.1
        (lieCorrectionZeroMixedConnectionHalfFib (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g_bg pp.1
          (Y pp.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ') := by
  classical
  have hY : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) pp.1 (Y pp.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ') :=
    Y.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have hLB := metricConnectionDifferenceLowered_selfFam_jointContMDiffOn (I := I) g₀ T T' hδ hδ'
  have hLA := metricConnectionDifferenceLowered_bgFam_jointContMDiffOn (I := I) g₀ T T' hδ hδ' g_bg
  have hprod1 := jointTensor0SProd_local (I := I) (p := 2) (q := 3)
    (S := metricPerturbationPathDomain δ δ')
    (fun pp : M × ℝ => Y pp.1)
    (fun pp : M × ℝ => metricConnectionDifferenceLoweredFib (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g₀ pp.1)
    hY hLB
  have hprod1' : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 5 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 5 ℝ E)
        (E := fun z : M => Tensor0SSpace 5 I z) pp.1
        (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) pp.1
          (metricConnectionDifferenceLoweredFib (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g₀ pp.1) (Y pp.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ') := by
    refine hprod1.congr (fun pp _ => ?_)
    refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 5 ℝ E)
      (E := fun z : M => Tensor0SSpace 5 I z) pp.1 t) ?_
    rw [DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap_apply]
  have htr1 := lieCorrectionZeroTraceStepFam_jointContMDiffOn (I := I) g₀ T T' 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour
    hδ hδ' _ hprod1'
  have hprod2 := jointTensor0SProd_local (I := I) (p := 3) (q := 3)
    (S := metricPerturbationPathDomain δ δ')
    (fun pp : M × ℝ => lieCorrectionZeroTraceStep (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour pp.1
      (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) pp.1
        (metricConnectionDifferenceLoweredFib (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g₀ pp.1) (Y pp.1)))
    (fun pp : M × ℝ => metricConnectionDifferenceLoweredFib (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g_bg pp.1)
    htr1 hLA
  have hprod2' : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 6 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 6 ℝ E)
        (E := fun z : M => Tensor0SSpace 6 I z) pp.1
        (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) pp.1
          (metricConnectionDifferenceLoweredFib (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g_bg pp.1)
          (lieCorrectionZeroTraceStep (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) 3 lieCorrectionZeroMixedConnectionPermutationCycleZeroOneFour pp.1
            (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) pp.1
              (metricConnectionDifferenceLoweredFib (I := I)
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2)
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g₀ pp.1) (Y pp.1)))))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ') := by
    refine hprod2.congr (fun pp _ => ?_)
    refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 6 ℝ E)
      (E := fun z : M => Tensor0SSpace 6 I z) pp.1 t) ?_
    rw [DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap_apply]
  have htr2 := lieCorrectionZeroTraceStepFam_jointContMDiffOn (I := I) g₀ T T' 4 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoThreeOne
    hδ hδ' _ hprod2'
  have htr3 := lieCorrectionZeroTraceStepFam_jointContMDiffOn (I := I) g₀ T T' 2 lieCorrectionZeroMixedConnectionPermutationCycleZeroTwoOne
    hδ hδ' _ htr2
  refine htr3.congr (fun pp _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
    (E := fun z : M => Tensor0SSpace 2 I z) pp.1 t) ?_
  rw [lieCorrectionZeroMixedConnectionHalfFib]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem lieCorrectionZeroMixedConnectionFib_apply_jointContMDiffOn
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (g_bg : SmoothRiemannianMetric I M)
    (Y : Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun x : M => Tensor0SSpace 2 I x⟯) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) pp.1
        (lieCorrectionZeroMixedConnectionFib (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g_bg pp.1
          (Y pp.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ') := by
  classical
  have hhalf := lieCorrectionZeroMixedConnectionHalfFib_apply_jointContMDiffOn (I := I) g₀ T T' hδ hδ' g_bg Y
  have hswapRaw := domDomCongrField_jointContMDiffOn (I := I) (Equiv.swap 0 1)
    (S := metricPerturbationPathDomain δ δ')
    (fun pp : M × ℝ => lieCorrectionZeroMixedConnectionHalfFib (I := I) g₀
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g_bg pp.1 (Y pp.1)) hhalf
  have hswap : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) pp.1
        (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.reindexContinuousLinearMap (I := I) 2 (Equiv.swap 0 1) pp.1
          (lieCorrectionZeroMixedConnectionHalfFib (I := I) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g_bg pp.1 (Y pp.1))))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ') := by
    refine hswapRaw.congr (fun pp _ => ?_)
    refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
      (E := fun z : M => Tensor0SSpace 2 I z) pp.1 t) ?_
    rw [DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.reindexContinuousLinearMap_apply]
  have hadd := ContMDiffOn.add_bundle (b := Prod.fst) hhalf hswap
  have hs := ContMDiffOn.smul_bundle (b := Prod.fst) (f := fun _ => (2 : ℝ)) contMDiffOn_const hadd
  refine hs.congr (fun pp _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
    (E := fun z : M => Tensor0SSpace 2 I z) pp.1 t) ?_
  rw [lieCorrectionZeroMixedConnectionFib]
  rfl

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem lieCorrectionZeroRiemFib_apply_jointContMDiffOn
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (Y : Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun x : M => Tensor0SSpace 2 I x⟯) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) pp.1
        (lieCorrectionZeroRiemFib (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) pp.1 (Y pp.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ') := by
  classical
  have hY : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) pp.1 (Y pp.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ') :=
    Y.contMDiff.comp_contMDiffOn contMDiffOn_fst
  have hR : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 4 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 4 ℝ E)
        (E := fun z : M => Tensor0SSpace 4 I z) pp.1
        (lieCorrectionZeroRiemLoweredFib (I := I) g₀ pp.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ') :=
    (lieCorrectionZeroRiemLoweredFib_section_contMDiff (I := I) g₀).comp_contMDiffOn contMDiffOn_fst
  have hprod := jointTensor0SProd_local (I := I) (p := 2) (q := 4)
    (S := metricPerturbationPathDomain δ δ')
    (fun pp : M × ℝ => Y pp.1)
    (fun pp : M × ℝ => lieCorrectionZeroRiemLoweredFib (I := I) g₀ pp.1)
    hY hR
  have hprod' : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 6 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 6 ℝ E)
        (E := fun z : M => Tensor0SSpace 6 I z) pp.1
        (DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap (I := I) pp.1 (lieCorrectionZeroRiemLoweredFib (I := I) g₀ pp.1) (Y pp.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ') := by
    refine hprod.congr (fun pp _ => ?_)
    refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 6 ℝ E)
      (E := fun z : M => Tensor0SSpace 6 I z) pp.1 t) ?_
    rw [DifferentialGeometry.Tensor0SBundle.Tensor0SSpace.rightProductContinuousLinearMap_apply]
  have htr1 := lieCorrectionZeroTraceStepFixed_jointContMDiffOn (I := I) g₀ 4 lieCorrectionZeroRiemPerm1
    (S := metricPerturbationPathDomain δ δ') _ hprod'
  have htr2 := lieCorrectionZeroTraceStepFam_jointContMDiffOn (I := I) g₀ T T' 2 lieCorrectionZeroRiemPerm2
    hδ hδ' _ htr1
  have hs := ContMDiffOn.smul_bundle (b := Prod.fst) (f := fun _ => (-1 : ℝ)) contMDiffOn_const htr2
  refine hs.congr (fun pp _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
    (E := fun z : M => Tensor0SSpace 2 I z) pp.1 t) ?_
  rw [lieCorrectionZeroRiemFib]
  rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem lieCorrectionZeroTotalFib_apply_jointContMDiffOn
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (g_bg : SmoothRiemannianMetric I M)
    (Y : Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun x : M => Tensor0SSpace 2 I x⟯) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) pp.1
        (lieCorrectionZeroTotalFib (I := I) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g_bg pp.1
          (Y pp.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ') := by
  have h1 := lieCorrectionZeroInsertionFib_apply_jointContMDiffOn (I := I) g₀ T T' hδ hδ' g_bg Y
  have h2 := lieCorrectionZeroVBFib_apply_jointContMDiffOn (I := I) g₀ T T' hδ hδ' Y
  have h3 := lieCorrectionZeroMixedConnectionFib_apply_jointContMDiffOn (I := I) g₀ T T' hδ hδ' g_bg Y
  have h4 := lieCorrectionZeroRiemFib_apply_jointContMDiffOn (I := I) g₀ T T' hδ hδ' Y
  have h12 := ContMDiffOn.add_bundle (b := Prod.fst) h1 h2
  have h123 := ContMDiffOn.add_bundle (b := Prod.fst) h12 h3
  have h1234 := ContMDiffOn.add_bundle (b := Prod.fst) h123 h4
  refine h1234.congr (fun pp _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
    (E := fun z : M => Tensor0SSpace 2 I z) pp.1 t) ?_
  rw [lieCorrectionZeroTotalFib]
  rfl

private noncomputable def lieCorrectionZeroPathTotalFib
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (g_bg : SmoothRiemannianMetric I M) (pp : M × ℝ) :
    Tensor0SSpace 2 I pp.1 →L[ℝ] Tensor0SSpace 2 I pp.1 :=
  lieCorrectionZeroTotalFib (I := I) g₀
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' pp.2) g_bg pp.1

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem lieCorrectionZeroPathTotalFib_apply_jointContMDiffOn
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (g_bg : SmoothRiemannianMetric I M)
    (Y : Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun x : M => Tensor0SSpace 2 I x⟯) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) pp.1
        (lieCorrectionZeroPathTotalFib (I := I) g₀ T T' hδ hδ' g_bg pp (Y pp.1)))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ') := by
  simpa only [lieCorrectionZeroPathTotalFib] using
    lieCorrectionZeroTotalFib_apply_jointContMDiffOn (I := I) g₀ T T' hδ hδ' g_bg Y

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem lieCorrectionZeroPathTotalFib_jointContMDiffOn
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (g_bg : SmoothRiemannianMetric I M) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E →L[ℝ] Tensor0SModel 2 ℝ E)) ∞
      (fun pp : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E →L[ℝ] Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z →L[ℝ] Tensor0SSpace 2 I z) pp.1
        (lieCorrectionZeroPathTotalFib (I := I) g₀ T T' hδ hδ' g_bg pp))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain δ δ') := by
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SModel 2 ℝ E)
    (V₁ := fun x : M => Tensor0SSpace 2 I x)
    (F₂ := Tensor0SModel 2 ℝ E)
    (V₂ := fun x : M => Tensor0SSpace 2 I x)
    (φ := lieCorrectionZeroPathTotalFib (I := I) g₀ T T' hδ hδ' g_bg)
    (S := metricPerturbationPathDomain δ δ')
  intro Y
  have hY := lieCorrectionZeroPathTotalFib_apply_jointContMDiffOn
    (E := E) (H := H) (I := I) (M := M) (δ := δ) (δ' := δ')
    g₀ T T' hδ hδ' g_bg Y
  refine hY.congr (fun pp _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
    (E := fun z : M => Tensor0SSpace 2 I z) pp.1 t) ?_
  congr 1

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem lieCorrectionZero_path_joint
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (g_bg : SmoothRiemannianMetric I M) :
    JointlySmoothCcTensorFamily g₀ 2 2 (metricPerturbationPathDomain δ δ')
      (fun s => lieCorrectionZeroField (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g_bg) := by
  rw [JointlySmoothCcTensorFamily]
  have hCLM := lieCorrectionZeroPathTotalFib_jointContMDiffOn (I := I) g₀ T T'
    hδ hδ' g_bg
  refine hCLM.congr (fun pp _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (TensorRSModel 2 2 ℝ E)
    (E := fun z : M => TensorRSSpace 2 2 I z) pp.1 t) ?_
  rw [lieCorrectionZeroField_apply]
  exact rfl

end LieCorrectionZeroJoint

end DifferentialGeometry.Analysis.Spectral

end
