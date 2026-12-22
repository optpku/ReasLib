/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Decomposition.CovariantJet
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.Zero.JointSmoothness
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.MovingPairTrace

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory intervalIntegral
open scoped BigOperators Manifold Topology ContDiff

namespace DifferentialGeometry
namespace PDE
namespace RicciFlow
namespace IntrinsicSpectral

open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete Real E

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem RicciDeTurckPairing.cometricDoublePairTraceCoefficient_metricPerturbationPath_jointlySmooth
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {δ : Real}
    (hδ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) δ)
    (hδZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) δ) :
    JointlySmoothCcTensorFamily g 6 2 (metricPerturbationPathDomain δ δ)
      (fun t => cometricDoublePairTraceCoefficient g
        (metricPerturbationPath (I := I) g T 0 hδ hδZ t)) := by
  rw [JointlySmoothCcTensorFamily]
  have hCLM := contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SModel 6 Real E)
    (V₁ := fun x : M => Tensor0SSpace 6 I x)
    (F₂ := Tensor0SModel 2 Real E)
    (V₂ := fun x : M => Tensor0SSpace 2 I x)
    (φ := fun p : M × Real =>
      (show Tensor0SSpace 6 I p.1 →L[Real] Tensor0SSpace 2 I p.1 from
        (cometricDoublePairTraceCoefficient g
          (metricPerturbationPath (I := I) g T 0 hδ hδZ p.2)).toSection p.1))
    (S := metricPerturbationPathDomain δ δ)
    (fun Y => by
      have hY : ContMDiffOn (I.prod 𝓘(Real, Real))
          (I.prod 𝓘(Real, Tensor0SModel 6 Real E)) ∞
          (fun p : M × Real => TotalSpace.mk' (Tensor0SModel 6 Real E)
            (E := fun z : M => Tensor0SSpace 6 I z) p.1 (Y p.1))
          ((Set.univ : Set M) ×ˢ
            metricPerturbationPathDomain δ δ) :=
        Y.contMDiff.comp_contMDiffOn contMDiffOn_fst
      have h4 := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn
        (I := I) (p := 4) g T 0 hδ hδZ
        (fun p : M × Real => Y p.1) hY
      have h2 := cometricDoubleTraceFib_metricPerturbationPath_jointContMDiffOn
        (I := I) (p := 2) g T 0 hδ hδZ
        (fun p : M × Real =>
          cometricDoubleTraceFib (I := I)
            (metricPerturbationPath (I := I) g T 0 hδ hδZ p.2) 4 p.1
            (Y p.1)) h4
      refine h2.congr (fun p _ => ?_)
      refine congrArg (fun t => TotalSpace.mk' (Tensor0SModel 2 Real E)
        (E := fun z : M => Tensor0SSpace 2 I z) p.1 t) ?_
      rfl)
  refine hCLM.congr (fun p _ => ?_)
  refine congrArg (fun t => TotalSpace.mk' (TensorRSModel 6 2 Real E)
    (E := fun z : M => TensorRSSpace 6 2 I z) p.1 t) ?_
  rfl

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem edgePairMono_joint
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {delta : Real}
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    (G : SmoothCcTensor g 0 4) (sigma : Equiv.Perm (Fin 4)) :
    JointlySmoothCcTensorFamily g 2 2 (metricPerturbationPathDomain delta delta)
      (fun t => topOrderPairingCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) G sigma) := by
  have h := JointlySmoothCcTensorFamily.comp g
    (RicciDeTurckPairing.cometricDoublePairTraceCoefficient_metricPerturbationPath_jointlySmooth
      (I := I) (M := M) g T hdelta hdeltaZ)
    (JointlySmoothCcTensorFamily.const g
      (rsDomDomCongrSection (I := I) (M := M) g 2 6 pairTracePermutation
        (slotExtendIter (I := I) (M := M) g 0 4 2
          (domDomCongrSection (I := I) g
            (sigma.trans (Equiv.swap (0 : Fin 4) 2 *
              Equiv.swap (1 : Fin 4) 3)) G))))
  simpa only [topOrderPairingCoefficient] using h

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem edgeLiePair_joint
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {delta : Real}
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    (q : Fin 3 -> Equiv.Perm (Fin 4)) (epsilon : Fin 3 -> Real) :
    JointlySmoothCcTensorFamily g 2 2 (metricPerturbationPathDomain delta delta)
      (deTurckLieTopOrderPairingFamily (I := I) (M := M) g T hdelta hdeltaZ q epsilon) := by
  let G := iteratedCovGrad (I := I) g 0 2 2 T
  have hmono : ∀ sigma : Equiv.Perm (Fin 4),
      JointlySmoothCcTensorFamily g 2 2 (metricPerturbationPathDomain delta delta)
        (fun t => topOrderPairingCoefficient (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) G sigma) :=
    fun sigma => edgePairMono_joint (I := I) (M := M)
      g T hdelta hdeltaZ G sigma
  have hterm : ∀ i : Fin 3,
      JointlySmoothCcTensorFamily g 2 2 (metricPerturbationPathDomain delta delta)
        (fun t => epsilon i • ((1 / 2 : Real) •
          (topOrderPairingCoefficient (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) G (q i) +
            topOrderPairingCoefficient (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) G
              ((q i).trans (Equiv.swap (0 : Fin 4) 1))))) := by
    intro i
    exact JointlySmoothCcTensorFamily.smul g (epsilon i)
      (JointlySmoothCcTensorFamily.smul g (1 / 2 : Real)
        (JointlySmoothCcTensorFamily.add g
          (hmono (q i))
          (hmono ((q i).trans (Equiv.swap (0 : Fin 4) 1)))))
  have hsum := JointlySmoothCcTensorFamily.add g
    (JointlySmoothCcTensorFamily.add g (hterm 0) (hterm 1))
    (hterm 2)
  have hscaled := JointlySmoothCcTensorFamily.param_smul g hsum
  change JointlySmoothCcTensorFamily g 2 2 (metricPerturbationPathDomain delta delta)
    (fun t => t • ∑ i : Fin 3, epsilon i • ((1 / 2 : Real) •
      (topOrderPairingCoefficient (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) G (q i) +
        topOrderPairingCoefficient (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) G
          ((q i).trans (Equiv.swap (0 : Fin 4) 1)))))
  simpa only [Fin.sum_univ_three] using hscaled

omit [SigmaCompactSpace M] in
protected theorem Internal.ricciHalf_joint
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {delta : Real}
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta) :
    JointlySmoothCcTensorFamily g 2 2 (metricPerturbationPathDomain delta delta)
      (fun t => ricciPalatiniHalfCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t)) := by
  have hconn :=
    linearizedRicciConnectionDifferenceOrder0Coeff_jointContMDiffOn_smallPerturbationSet
      (I := I) (M := M) g T 0 hdelta hdeltaZ
  have hriem : JointlySmoothCcTensorFamily g 2 2 (metricPerturbationPathDomain delta delta)
    (fun t => ricciOrderZeroRiemannCoeff (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t)) := by
    rw [JointlySmoothCcTensorFamily]
    exact ricciOrderZeroRiemannCoeff_metricPerturbationPath_jointContMDiff
      (I := I) (M := M) g T 0 hdelta hdeltaZ
  have hsum := JointlySmoothCcTensorFamily.add g hconn
    (JointlySmoothCcTensorFamily.smul g (1 / 2 : Real) hriem)
  simpa only [ricciPalatiniHalfCoefficient, linearizedRicciConnectionDifferenceOrder0Coeff] using hsum

omit [SigmaCompactSpace M] in
protected theorem Internal.ricciDecomposition0_joint
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {delta : Real}
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta) :
    JointlySmoothCcTensorFamily g 2 2 (metricPerturbationPathDomain delta delta)
      (fun t => ricciDecomposition0 (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) (t • T)) := by
  have hriem := JointlySmoothCcTensorFamily.const g (S := metricPerturbationPathDomain delta delta)
    (ricciOrderZeroRiemannCoeff (I := I) (M := M) g g)
  have hAA :=
    ricciOrderZeroAACommCoeffField_metricPerturbationPath_covariantJetJointSmoothness
      (I := I) (M := M) g T hdelta hdeltaZ
  have hBackground :=
    ricciOrderZeroBackgroundRCommCoeffField_metricPerturbationPath_covariantJetJointSmoothness
      (I := I) (M := M) g T hdelta hdeltaZ
  have hBackground0 := JointlySmoothCcTensorFamily.const g (S := metricPerturbationPathDomain delta delta)
    (ricciOrderZeroBackgroundCurvatureCoeffField (I := I) (M := M) g g)
  have hBackgroundDiff := JointlySmoothCcTensorFamily.sub g hBackground hBackground0
  have hSwap := JointlySmoothCcTensorFamily.comp g
    hBackgroundDiff
    (JointlySmoothCcTensorFamily.const g
      (ccSlotSwapField (I := I) (M := M) g))
  have hSharp :=
    ricciCovariantTermSharpGradKoszulResidualField_metricPerturbationPath_covariantJetJointSmoothness
      (I := I) (M := M) g T hdelta hdeltaZ
  have hFold :=
    ricciContractionRemainderField_metricPerturbationPath_covariantJetJointSmoothness
      (I := I) (M := M) g T hdelta hdeltaZ
  have htail := JointlySmoothCcTensorFamily.sub g
    (JointlySmoothCcTensorFamily.add g hSwap
      (JointlySmoothCcTensorFamily.smul g (1 / 2 : Real) hSharp))
    hFold
  have hinner := JointlySmoothCcTensorFamily.add g hAA htail
  have hall := JointlySmoothCcTensorFamily.add g hriem
    (JointlySmoothCcTensorFamily.smul g (2 : Real) hinner)
  simpa only [ricciDecomposition0] using hall

omit [SigmaCompactSpace M] in
private theorem covDeriv_joint
    (g g_bg : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {delta : Real}
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta) :
    JointlySmoothCcTensorFamily g 2 2 (metricPerturbationPathDomain delta delta)
      (fun t => deTurckLieCovariantDerivativeTermField (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) g_bg) := by
  rw [JointlySmoothCcTensorFamily]
  exact (deTurckLieConnectionDifferenceDerivativeBiContrFib_metricPerturbationPath_jointContMDiffOn
    (I := I) (M := M) g T 0 hdelta hdeltaZ g_bg).congr
      (fun p _ => by rfl)

omit [SigmaCompactSpace M] in
private theorem endo_joint
    (g g_bg : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {delta : Real}
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta) :
    JointlySmoothCcTensorFamily g 2 2 (metricPerturbationPathDomain delta delta)
      (fun t => deTurckLieEndoTermField (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) g_bg) := by
  have hall := deTurckLieCoeffField_metricPerturbationPath_jointContMDiff
    (I := I) (M := M) g T 0 hdelta hdeltaZ g_bg
  have hcov := covDeriv_joint (I := I) (M := M)
    g g_bg T hdelta hdeltaZ
  have hsub := JointlySmoothCcTensorFamily.sub g hall hcov
  simpa only [deTurckLieCoeffField_eq_covDerivTerm_add_endoTerm,
    add_sub_cancel_left] using hsub

omit [SigmaCompactSpace M] in
theorem lieDecomposition_joint
    (g g_bg : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {delta : Real}
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta) :
    JointlySmoothCcTensorFamily g 2 2 (metricPerturbationPathDomain delta delta)
      (fun t => lieDecomposition0 (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) g_bg
        T hdelta hdeltaZ t) := by
  exact JointlySmoothCcTensorFamily.sub g
    (covDeriv_joint (I := I) (M := M) g g_bg T hdelta hdeltaZ)
    (edgeLiePair_joint (I := I) (M := M)
      g T hdelta hdeltaZ lieDecompositionQ lieDecompositionEps)

omit [SigmaCompactSpace M] in
theorem rhsDecomposition0_joint
    (g g_bg : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {delta : Real}
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta) :
    JointlySmoothCcTensorFamily g 2 2 (metricPerturbationPathDomain delta delta)
      (rhsDecomposition0 (I := I) (M := M) g g_bg T hdelta hdeltaZ) := by
  have hRicci := Internal.ricciHalf_joint (I := I) (M := M)
    g T hdelta hdeltaZ
  have hDecomposition := Internal.ricciDecomposition0_joint (I := I) (M := M)
    g T hdelta hdeltaZ
  have hLie := lieDecomposition_joint (I := I) (M := M)
    g g_bg T hdelta hdeltaZ
  have hEndo := endo_joint (I := I) (M := M)
    g g_bg T hdelta hdeltaZ
  have hCorrection := lieCorrectionZero_path_joint (I := I) (M := M)
    g T 0 hdelta hdeltaZ g_bg
  have hhead := JointlySmoothCcTensorFamily.add g
    (JointlySmoothCcTensorFamily.smul g (-2 : Real) hRicci)
    hDecomposition
  have htail := JointlySmoothCcTensorFamily.add g
    (JointlySmoothCcTensorFamily.add g hLie hEndo) hCorrection
  have hall := JointlySmoothCcTensorFamily.add g hhead htail
  have hfamily :
      rhsDecomposition0 (I := I) (M := M) g g_bg T hdelta hdeltaZ =
        fun s =>
          (-2 : Real) • ricciPalatiniHalfCoefficient (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) +
            ricciDecomposition0 (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) (s • T) +
            (lieDecomposition0 (I := I) (M := M) g
                (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) g_bg
                T hdelta hdeltaZ s +
              deTurckLieEndoTermField (I := I) (M := M) g
                (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) g_bg +
              lieCorrectionZeroField (I := I) (M := M) g
                (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ s) g_bg) := by
    rfl
  rw [hfamily]
  exact hall

def rhsDecomposition0Int
    (g g_bg : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {delta : Real} (hdelta_lt : delta < 1)
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta) :
    SmoothCcTensor g 2 2 :=
  pathIntegralCoeffField (I := I) (M := M) g 2 2
    (rhsDecomposition0 (I := I) (M := M) g g_bg T hdelta hdeltaZ)
    (metricPerturbationPathDomain delta delta) metricPerturbationPathDomain_isOpen
    (by
      rw [Set.uIcc_of_le zero_le_one]
      exact Icc_subset_metricPerturbationPathDomain hdelta_lt hdelta_lt)
    (rhsDecomposition0_joint (I := I) (M := M) g g_bg T hdelta hdeltaZ)

def rhsDecompositionTopInt
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {delta : Real} (hdelta_lt : delta < 1)
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta) :
    SmoothCcTensor g 4 2 :=
  pathIntegralCoeffField (I := I) (M := M) g 4 2
    (rhsDecompositionTop (I := I) (M := M) g T hdelta hdeltaZ)
    (metricPerturbationPathDomain delta delta) metricPerturbationPathDomain_isOpen
    (by
      rw [Set.uIcc_of_le zero_le_one]
      exact Icc_subset_metricPerturbationPathDomain hdelta_lt hdelta_lt)
    (rhsDecompositionTop_joint (I := I) (M := M) g T
      hdelta_lt hdelta hdeltaZ)

theorem rhs_sub_zero_decomposition
    (g g_bg : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    (hTsymm : ∀ (x : M) (v w : TangentSpace I x),
      ccTensorBilin (I := I) g T x v w =
        ccTensorBilin (I := I) g T x w v)
    {delta : Real} (hdelta_lt : delta < 1)
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta) :
    deTurckRHSAtMetricPerturbation (I := I) g g_bg T hdelta_lt hdelta -
        deTurckRHSAtMetricPerturbation (I := I) g g_bg 0 hdelta_lt hdeltaZ =
      operatorFieldApply (I := I) (M := M) g 2 2
          (rhsDecomposition0Int (I := I) (M := M) g g_bg T
            hdelta_lt hdelta hdeltaZ) T +
        operatorFieldApply (I := I) (M := M) g 3 2
          (ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M) g g_bg T 0
            hdelta_lt hdelta hdelta_lt hdeltaZ)
          (iteratedCovGrad (I := I) g 0 2 1 T) +
        operatorFieldApply (I := I) (M := M) g 4 2
          (rhsDecompositionTopInt (I := I) (M := M) g T
            hdelta_lt hdelta hdeltaZ)
          (iteratedCovGrad (I := I) g 0 2 2 T) := by
  classical
  have hSI : Set.uIcc (0 : Real) 1 ⊆
      metricPerturbationPathDomain delta delta := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hdelta_lt hdelta_lt
  have hSopen : IsOpen (metricPerturbationPathDomain delta delta) :=
    metricPerturbationPathDomain_isOpen
  refine deTurckRHSAtMetricPerturbation_sub_eq_of_slope g g_bg T 0
    hdelta_lt hdelta hdelta_lt hdeltaZ T
    (iteratedCovGrad g 0 2 1 T) (iteratedCovGrad g 0 2 2 T) hSopen hSI
    (rhsDecomposition0_joint g g_bg T hdelta hdeltaZ)
    (ricciDeTurckRemainderFirstOrderCoefficient_path_joint g g_bg T 0 hdelta hdeltaZ)
    (rhsDecompositionTop_joint g T hdelta_lt hdelta hdeltaZ) ?_
  intro x v w s hs
  rw [rhsSlope_decomposition g g_bg T hTsymm hdelta_lt hdelta hdeltaZ x v w hs]

end IntrinsicSpectral
end RicciFlow
end PDE
end DifferentialGeometry

end
