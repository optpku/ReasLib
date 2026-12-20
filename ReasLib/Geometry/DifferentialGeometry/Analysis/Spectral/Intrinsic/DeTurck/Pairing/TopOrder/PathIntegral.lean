/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Pairing.TopOrder.Polarization
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.TensorFamily
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.RiemannianBundle

open DifferentialGeometry.TensorMetric (
  tensorInnerPointwise)

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory intervalIntegral
open scoped BigOperators Manifold Topology ContDiff RealInnerProductSpace

namespace DifferentialGeometry
namespace PDE
namespace RicciFlow
namespace IntrinsicSpectral

open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete Real E

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem joint_perm
    (g : SmoothRiemannianMetric I M) {d : ℕ} {S : Set Real}
    (rho : Equiv.Perm (Fin d)) (A : Real → SmoothCcTensor g 0 d)
    (hA : JointlySmoothCcTensorFamily (I := I) g 0 d S A) :
    JointlySmoothCcTensorFamily (I := I) g 0 d S
      (fun t => domDomCongrSection (I := I) g rho (A t)) := by
  have hP := JointlySmoothCcTensorFamily.const (I := I) (M := M) (S := S) g
    (permCoeff (I := I) (M := M) g rho)
  have h := JointlySmoothCcTensorFamily.comp (I := I) (M := M)
    (a := 0) (b := d) (c := d) g hP hA
  simpa only [operatorFieldComposition_permCoeff_zero (I := I) (M := M)] using h

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem edgeSlot_joint
    (g : SmoothRiemannianMetric I M) (T : SmoothCcTensor g 0 2)
    {delta : Real}
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    (j : Fin 2) (A : Real → SmoothCcTensor g 0 2)
    (hA : JointlySmoothCcTensorFamily (I := I) g 0 2
      (metricPerturbationPathDomain delta delta) A) :
    JointlySmoothCcTensorFamily (I := I) g 0 2
      (metricPerturbationPathDomain delta delta)
      (fun t => secondSlotInsertionCoefficient (I := I) (M := M) g
        (metricComparisonEndomorphismField (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t)) j (A t)) := by
  let rho : Equiv.Perm (Fin 2) := Equiv.swap (0 : Fin 2) j
  have hAperm := joint_perm (I := I) (M := M) g rho A hA
  have hOp := JointlySmoothCcTensorFamily.slotInsertComparison (I := I) (M := M) g 1 T hdelta hdeltaZ
  have hApp := JointlySmoothCcTensorFamily.comp (I := I) (M := M)
    (a := 0) (b := 2) (c := 2) g hOp hAperm
  have hOut := joint_perm (I := I) (M := M) g rho _ hApp
  simpa only [secondSlotInsertionCoefficient, rho, operatorFieldComposition_zero_eq_operatorFieldApply] using hOut

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem edgeRaise_joint
    (g : SmoothRiemannianMetric I M) (T P : SmoothCcTensor g 0 2)
    {delta : Real}
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta) :
    JointlySmoothCcTensorFamily (I := I) g 0 2
      (metricPerturbationPathDomain delta delta)
      (fun t => secondSlotMetricComparisonCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) P) := by
  have hP := JointlySmoothCcTensorFamily.const (I := I) (M := M)
    (S := metricPerturbationPathDomain delta delta) g P
  have h0 := edgeSlot_joint (I := I) (M := M)
    g T hdelta hdeltaZ 0 (fun _ => P) hP
  have h1 := edgeSlot_joint (I := I) (M := M)
    g T hdelta hdeltaZ 1 _ h0
  simpa only [secondSlotMetricComparisonCoefficient] using h1

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem edgeProd_joint
    (g : SmoothRiemannianMetric I M) {S : Set Real}
    (A : Real → SmoothCcTensor g 0 2) (V : SmoothCcTensor g 0 2)
    (hA : JointlySmoothCcTensorFamily (I := I) g 0 2 S A) :
    JointlySmoothCcTensorFamily (I := I) g 0 4 S
      (fun t => fourTensorProductCoefficient (I := I) (M := M) g (A t) V) := by
  have hC := JointlySmoothCcTensorFamily.const (I := I) (M := M) (S := S) g
    (slotExtendIter (I := I) (M := M) g 0 2 2 V)
  have h := JointlySmoothCcTensorFamily.comp (I := I) (M := M)
    (a := 0) (b := 2) (c := 4) g hC hA
  simpa only [fourTensorProductCoefficient, operatorFieldComposition_zero_eq_operatorFieldApply] using h

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem edgePartner_joint
    (g : SmoothRiemannianMetric I M) (T P V : SmoothCcTensor g 0 2)
    {delta : Real}
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    (sigma : Equiv.Perm (Fin 4)) :
    JointlySmoothCcTensorFamily (I := I) g 0 4
      (metricPerturbationPathDomain delta delta)
      (fun t => topOrderBilinearPairingAdjointCoefficient (I := I) (M := M) g
        (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) P V sigma) := by
  have hRaise := edgeRaise_joint (I := I) (M := M)
    g T P hdelta hdeltaZ
  have hProd := edgeProd_joint (I := I) (M := M) g _ V hRaise
  have hPerm := joint_perm (I := I) (M := M) g sigma.symm _ hProd
  simpa only [topOrderBilinearPairingAdjointCoefficient] using hPerm

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem ricciDeTurckTopOrderPairingCoefficient_joint_contDiff
    (g : SmoothRiemannianMetric I M) (T U : SmoothCcTensor g 0 2)
    {delta : Real}
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    (qA qB : Fin 4 → Equiv.Perm (Fin 4))
    (q : Fin 3 → Equiv.Perm (Fin 4)) (epsilon : Fin 3 → Real) :
    JointlySmoothCcTensorFamily (I := I) g 2 2
      (metricPerturbationPathDomain delta delta)
      (ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T U hdelta hdeltaZ
        qA qB q epsilon) := by
  let G := iteratedCovGrad (I := I) g 0 2 2 U
  have hmono : ∀ sigma : Equiv.Perm (Fin 4),
      JointlySmoothCcTensorFamily (I := I) g 2 2
        (metricPerturbationPathDomain delta delta)
        (fun t => topOrderPairingCoefficient (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) G sigma) :=
    fun sigma => edgePairMono_joint (I := I) (M := M)
      g T hdelta hdeltaZ G sigma
  have hkernel : ∀ qs : Fin 4 → Equiv.Perm (Fin 4),
      JointlySmoothCcTensorFamily (I := I) g 2 2
        (metricPerturbationPathDomain delta delta)
        (fun t => riemannTopOrderPairingCoefficient (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) G qs) := by
    intro qs
    have hsum := JointlySmoothCcTensorFamily.sub (I := I) (M := M) g
      (JointlySmoothCcTensorFamily.sub (I := I) (M := M) g
        (JointlySmoothCcTensorFamily.add (I := I) (M := M) g (hmono (qs 0)) (hmono (qs 1)))
        (hmono (qs 2)))
      (hmono (qs 3))
    simpa only [riemannTopOrderPairingCoefficient] using
      JointlySmoothCcTensorFamily.smul (I := I) (M := M) g (1 / 2 : Real) hsum
  have hR0 := JointlySmoothCcTensorFamily.add (I := I) (M := M) g (hkernel qA) (hkernel qB)
  have hR1 := JointlySmoothCcTensorFamily.smul (I := I) (M := M) g (1 / 2 : Real) hR0
  have hR2 := JointlySmoothCcTensorFamily.param_smul (I := I) (M := M) g hR1
  have hR := JointlySmoothCcTensorFamily.smul (I := I) (M := M) g (2 : Real) hR2
  have hterm : ∀ i : Fin 3,
      JointlySmoothCcTensorFamily (I := I) g 2 2
        (metricPerturbationPathDomain delta delta)
        (fun t => epsilon i • ((1 / 2 : Real) •
          (topOrderPairingCoefficient (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) G (q i) +
            topOrderPairingCoefficient (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) G
              ((q i).trans (Equiv.swap (0 : Fin 4) 1))))) := by
    intro i
    exact JointlySmoothCcTensorFamily.smul (I := I) (M := M) g (epsilon i)
      (JointlySmoothCcTensorFamily.smul (I := I) (M := M) g (1 / 2 : Real)
        (JointlySmoothCcTensorFamily.add (I := I) (M := M) g
          (hmono (q i))
          (hmono ((q i).trans (Equiv.swap (0 : Fin 4) 1)))))
  have hL0 := JointlySmoothCcTensorFamily.add (I := I) (M := M) g
    (JointlySmoothCcTensorFamily.add (I := I) (M := M) g (hterm 0) (hterm 1)) (hterm 2)
  have hL := JointlySmoothCcTensorFamily.param_smul (I := I) (M := M) g hL0
  have hall := JointlySmoothCcTensorFamily.add (I := I) (M := M) g hR hL
  change JointlySmoothCcTensorFamily (I := I) g 2 2
    (metricPerturbationPathDomain delta delta)
    (fun t =>
      (2 : Real) • (t • ((1 / 2 : Real) •
        (riemannTopOrderPairingCoefficient (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) G qA +
          riemannTopOrderPairingCoefficient (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) G qB))) +
      t • ∑ i : Fin 3, epsilon i • ((1 / 2 : Real) •
        (topOrderPairingCoefficient (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) G (q i) +
          topOrderPairingCoefficient (I := I) (M := M) g
            (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) G
            ((q i).trans (Equiv.swap (0 : Fin 4) 1)))))
  simpa only [Fin.sum_univ_three] using hall

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem edgeTopPartner_joint
    (g : SmoothRiemannianMetric I M) (T P V : SmoothCcTensor g 0 2)
    {delta : Real}
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    (qA qB : Fin 4 → Equiv.Perm (Fin 4))
    (q : Fin 3 → Equiv.Perm (Fin 4)) (epsilon : Fin 3 → Real) :
    JointlySmoothCcTensorFamily (I := I) g 0 4
      (metricPerturbationPathDomain delta delta)
      (ricciDeTurckTopOrderBilinearPairingAdjoint (I := I) (M := M) g T P V hdelta hdeltaZ
        qA qB q epsilon) := by
  have hmono : ∀ sigma : Equiv.Perm (Fin 4),
      JointlySmoothCcTensorFamily (I := I) g 0 4
        (metricPerturbationPathDomain delta delta)
        (fun t => topOrderBilinearPairingAdjointCoefficient (I := I) (M := M) g
          (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) P V sigma) :=
    fun sigma => edgePartner_joint (I := I) (M := M)
      g T P V hdelta hdeltaZ sigma
  have hkernel : ∀ qs : Fin 4 → Equiv.Perm (Fin 4),
      JointlySmoothCcTensorFamily (I := I) g 0 4
        (metricPerturbationPathDomain delta delta)
        (fun t => (1 / 2 : Real) •
          (topOrderBilinearPairingAdjointCoefficient (I := I) (M := M) g
                (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) P V (qs 0) +
            topOrderBilinearPairingAdjointCoefficient (I := I) (M := M) g
                (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) P V (qs 1) -
            topOrderBilinearPairingAdjointCoefficient (I := I) (M := M) g
                (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) P V (qs 2) -
            topOrderBilinearPairingAdjointCoefficient (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) P V (qs 3))) := by
    intro qs
    have hsum := JointlySmoothCcTensorFamily.sub (I := I) (M := M) g
      (JointlySmoothCcTensorFamily.sub (I := I) (M := M) g
        (JointlySmoothCcTensorFamily.add (I := I) (M := M) g (hmono (qs 0)) (hmono (qs 1)))
        (hmono (qs 2)))
      (hmono (qs 3))
    exact JointlySmoothCcTensorFamily.smul (I := I) (M := M) g (1 / 2 : Real) hsum
  have hR0 := JointlySmoothCcTensorFamily.add (I := I) (M := M) g (hkernel qA) (hkernel qB)
  have hR1 := JointlySmoothCcTensorFamily.smul (I := I) (M := M) g (1 / 2 : Real) hR0
  have hR2 := JointlySmoothCcTensorFamily.param_smul (I := I) (M := M) g hR1
  have hR := JointlySmoothCcTensorFamily.smul (I := I) (M := M) g (2 : Real) hR2
  have hterm : ∀ i : Fin 3,
      JointlySmoothCcTensorFamily (I := I) g 0 4
        (metricPerturbationPathDomain delta delta)
        (fun t => epsilon i • ((1 / 2 : Real) •
          (topOrderBilinearPairingAdjointCoefficient (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) P V (q i) +
            topOrderBilinearPairingAdjointCoefficient (I := I) (M := M) g
              (metricPerturbationPath (I := I) g T 0 hdelta hdeltaZ t) P V
              ((q i).trans (Equiv.swap (0 : Fin 4) 1))))) := by
    intro i
    exact JointlySmoothCcTensorFamily.smul (I := I) (M := M) g (epsilon i)
      (JointlySmoothCcTensorFamily.smul (I := I) (M := M) g (1 / 2 : Real)
        (JointlySmoothCcTensorFamily.add (I := I) (M := M) g
          (hmono (q i))
          (hmono ((q i).trans (Equiv.swap (0 : Fin 4) 1)))))
  have hL0 := JointlySmoothCcTensorFamily.add (I := I) (M := M) g
    (JointlySmoothCcTensorFamily.add (I := I) (M := M) g (hterm 0) (hterm 1)) (hterm 2)
  have hL := JointlySmoothCcTensorFamily.param_smul (I := I) (M := M) g hL0
  have hall := JointlySmoothCcTensorFamily.add (I := I) (M := M) g hR hL
  refine hall.congr (fun p _ => ?_)
  refine congrArg (fun z => TotalSpace.mk' (TensorRSModel 0 4 Real E)
    (E := fun x : M => TensorRSSpace 0 4 I x) p.1 z) ?_
  simp only [ricciDeTurckTopOrderBilinearPairingAdjoint, Fin.sum_univ_three]

def ricciDeTurckTopOrderPathIntegralCoefficient
    (g : SmoothRiemannianMetric I M) (T U : SmoothCcTensor g 0 2)
    {delta : Real} (hdelta_lt : delta < 1)
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    (qA qB : Fin 4 → Equiv.Perm (Fin 4))
    (q : Fin 3 → Equiv.Perm (Fin 4)) (epsilon : Fin 3 → Real) :
    SmoothCcTensor g 2 2 :=
  pathIntegralCoeffField (I := I) (M := M) g 2 2
    (ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T U hdelta hdeltaZ
      qA qB q epsilon)
    (metricPerturbationPathDomain delta delta) metricPerturbationPathDomain_isOpen
    (by
      rw [Set.uIcc_of_le zero_le_one]
      exact Icc_subset_metricPerturbationPathDomain hdelta_lt hdelta_lt)
    (ricciDeTurckTopOrderPairingCoefficient_joint_contDiff (I := I) (M := M)
      g T U hdelta hdeltaZ qA qB q epsilon)

def ricciDeTurckTopOrderPathIntegralAdjoint
    (g : SmoothRiemannianMetric I M) (T P V : SmoothCcTensor g 0 2)
    {delta : Real} (hdelta_lt : delta < 1)
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    (qA qB : Fin 4 → Equiv.Perm (Fin 4))
    (q : Fin 3 → Equiv.Perm (Fin 4)) (epsilon : Fin 3 → Real) :
    SmoothCcTensor g 0 4 :=
  pathIntegralCoeffField (I := I) (M := M) g 0 4
    (ricciDeTurckTopOrderBilinearPairingAdjoint (I := I) (M := M) g T P V hdelta hdeltaZ
      qA qB q epsilon)
    (metricPerturbationPathDomain delta delta) metricPerturbationPathDomain_isOpen
    (by
      rw [Set.uIcc_of_le zero_le_one]
      exact Icc_subset_metricPerturbationPathDomain hdelta_lt hdelta_lt)
    (edgeTopPartner_joint (I := I) (M := M)
      g T P V hdelta hdeltaZ qA qB q epsilon)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
theorem ricciDeTurckTopOrderPathIntegralCoefficient_apply
    (g : SmoothRiemannianMetric I M) (T U P : SmoothCcTensor g 0 2)
    {delta : Real} (hdelta_lt : delta < 1)
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    (qA qB : Fin 4 → Equiv.Perm (Fin 4))
    (q : Fin 3 → Equiv.Perm (Fin 4)) (epsilon : Fin 3 → Real) :
    operatorFieldApply (I := I) (M := M) g 2 2
        (ricciDeTurckTopOrderPathIntegralCoefficient (I := I) (M := M) g T U hdelta_lt
          hdelta hdeltaZ qA qB q epsilon) P =
      pathIntegralCoeffField (I := I) (M := M) g 0 2
        (fun t => ccOperatorFieldComp (I := I) (M := M) g 0 2 2
          (ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T U hdelta hdeltaZ
            qA qB q epsilon t) P)
        (metricPerturbationPathDomain delta delta) metricPerturbationPathDomain_isOpen
        (by
          rw [Set.uIcc_of_le zero_le_one]
          exact Icc_subset_metricPerturbationPathDomain hdelta_lt hdelta_lt)
        (by
          have hA := ricciDeTurckTopOrderPairingCoefficient_joint_contDiff (I := I) (M := M)
            g T U hdelta hdeltaZ qA qB q epsilon
          have hP := JointlySmoothCcTensorFamily.const (I := I) (M := M)
            (S := metricPerturbationPathDomain delta delta) g P
          simpa only using JointlySmoothCcTensorFamily.comp (I := I) (M := M)
            (a := 0) (b := 2) (c := 2) g hA hP) := by
  classical
  let S : Set Real := metricPerturbationPathDomain delta delta
  have hS : IsOpen S := metricPerturbationPathDomain_isOpen
  have hSI : Set.uIcc (0 : Real) 1 ⊆ S := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hdelta_lt hdelta_lt
  let A : Real → SmoothCcTensor g 2 2 :=
    ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T U hdelta hdeltaZ
      qA qB q epsilon
  let AP : Real → SmoothCcTensor g 0 2 := fun t =>
    ccOperatorFieldComp (I := I) (M := M) g 0 2 2 (A t) P
  have hA : JointlySmoothCcTensorFamily (I := I) g 2 2 S A := by
    simpa only [S, A] using ricciDeTurckTopOrderPairingCoefficient_joint_contDiff (I := I) (M := M)
      g T U hdelta hdeltaZ qA qB q epsilon
  have hP := JointlySmoothCcTensorFamily.const (I := I) (M := M) (S := S) g P
  have hAP : JointlySmoothCcTensorFamily (I := I) g 0 2 S AP := by
    simpa only [AP] using JointlySmoothCcTensorFamily.comp (I := I) (M := M)
      (a := 0) (b := 2) (c := 2) g hA hP
  have happ := pathIntegralCoeffField_comp_right g A P S hS hSI hA
  simpa only [S, A, AP, ricciDeTurckTopOrderPathIntegralCoefficient,
    operatorFieldComposition_zero_eq_operatorFieldApply] using happ

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem path_inner_point
    (g : SmoothRiemannianMetric I M)
    (V : SmoothCcTensor g 0 2) (G : SmoothCcTensor g 0 4)
    (A : Real → SmoothCcTensor g 0 2)
    (Z : Real → SmoothCcTensor g 0 4)
    (S : Set Real) (hS : IsOpen S) (hSI : Set.uIcc (0 : Real) 1 ⊆ S)
    (hA : JointlySmoothCcTensorFamily (I := I) g 0 2 S A)
    (hZ : JointlySmoothCcTensorFamily (I := I) g 0 4 S Z)
    (hpoint : ∀ t : Real, ∀ x : M,
      tensorInnerPointwise (I := I) (M := M) g 0 2 x
          (V.toFun x) ((A t).toFun x) =
        tensorInnerPointwise (I := I) (M := M) g 0 4 x
          ((Z t).toFun x) (G.toFun x)) :
    Inner.inner Real V
        (pathIntegralCoeffField (I := I) (M := M) g 0 2
          A S hS hSI hA) =
      Inner.inner Real
        (pathIntegralCoeffField (I := I) (M := M) g 0 4
          Z S hS hSI hZ) G := by
  rw [SmoothCcTensor.inner_def, SmoothCcTensor.inner_def]
  unfold tensorL2Inner
  refine MeasureTheory.integral_congr_ae
    (Filter.Eventually.of_forall fun x => ?_)
  have hcontA := jointContMDiff_toModel_continuous_slice
    (I := I) g 0 2 A S hA x
  have hcontZ := jointContMDiff_toModel_continuous_slice
    (I := I) g 0 4 Z S hZ x
  have hAInt : IntervalIntegrable
      (fun t : Real => TensorRSSpace.toModel ((A t).toSection x))
      volume 0 1 := (hcontA.mono hSI).intervalIntegrable
  have hZInt : IntervalIntegrable
      (fun t : Real => TensorRSSpace.toModel ((Z t).toSection x))
      volume 0 1 := (hcontZ.mono hSI).intervalIntegrable
  let LV : TensorRSModel 0 2 Real E →L[Real] Real :=
    DifferentialGeometry.Tensor.TensorRSRiemannianBundle.innerModelCLMRS
      (I := I) (M := M) g 0 2 x (V.toFun x)
  let LG : TensorRSModel 0 4 Real E →L[Real] Real :=
    (ContinuousLinearMap.apply Real Real (G.toFun x)).comp
      (DifferentialGeometry.Tensor.TensorRSRiemannianBundle.innerModelCLMRS
        (I := I) (M := M) g 0 4 x)
  change LV (TensorRSSpace.toModel
      ((pathIntegralCoeffField (I := I) (M := M) g 0 2
        A S hS hSI hA).toSection x)) =
    LG (TensorRSSpace.toModel
      ((pathIntegralCoeffField (I := I) (M := M) g 0 4
        Z S hS hSI hZ).toSection x))
  rw [pathIntegralCoeffField_toModel, pathIntegralCoeffField_toModel]
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm LV hAInt]
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm LG hZInt]
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  change tensorInnerPointwise (I := I) (M := M) g 0 2 x
      (V.toFun x) ((A t).toFun x) =
    tensorInnerPointwise (I := I) (M := M) g 0 4 x
      ((Z t).toFun x) (G.toFun x)
  exact hpoint t x

omit [BoundarylessManifold I M] in
theorem ricciDeTurckTopOrderPathIntegral_inner
    (g : SmoothRiemannianMetric I M) (T P U V : SmoothCcTensor g 0 2)
    {delta : Real} (hdelta_lt : delta < 1)
    (hdelta : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g T) delta)
    (hdeltaZ : gFibreOpBound (I := I) (M := M) g
      (ccTensorBilinSymm (I := I) g (0 : SmoothCcTensor g 0 2)) delta)
    (qA qB : Fin 4 → Equiv.Perm (Fin 4))
    (q : Fin 3 → Equiv.Perm (Fin 4)) (epsilon : Fin 3 → Real) :
    Inner.inner Real V
        (operatorFieldApply (I := I) (M := M) g 2 2
          (ricciDeTurckTopOrderPathIntegralCoefficient (I := I) (M := M) g T U hdelta_lt
            hdelta hdeltaZ qA qB q epsilon) P) =
      Inner.inner Real
        (ricciDeTurckTopOrderPathIntegralAdjoint (I := I) (M := M) g T P V hdelta_lt
          hdelta hdeltaZ qA qB q epsilon)
        (iteratedCovGrad (I := I) g 0 2 2 U) := by
  let S : Set Real := metricPerturbationPathDomain delta delta
  have hS : IsOpen S := metricPerturbationPathDomain_isOpen
  have hSI : Set.uIcc (0 : Real) 1 ⊆ S := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hdelta_lt hdelta_lt
  let A : Real → SmoothCcTensor g 2 2 :=
    ricciDeTurckTopOrderBilinearPairingCoefficient (I := I) (M := M) g T U hdelta hdeltaZ
      qA qB q epsilon
  let Z : Real → SmoothCcTensor g 0 4 :=
    ricciDeTurckTopOrderBilinearPairingAdjoint (I := I) (M := M) g T P V hdelta hdeltaZ
      qA qB q epsilon
  let AP : Real → SmoothCcTensor g 0 2 := fun t =>
    ccOperatorFieldComp (I := I) (M := M) g 0 2 2 (A t) P
  have hA : JointlySmoothCcTensorFamily (I := I) g 2 2 S A := by
    simpa only [S, A] using ricciDeTurckTopOrderPairingCoefficient_joint_contDiff (I := I) (M := M)
      g T U hdelta hdeltaZ qA qB q epsilon
  have hZ : JointlySmoothCcTensorFamily (I := I) g 0 4 S Z := by
    simpa only [S, Z] using edgeTopPartner_joint (I := I) (M := M)
      g T P V hdelta hdeltaZ qA qB q epsilon
  have hP := JointlySmoothCcTensorFamily.const (I := I) (M := M) (S := S) g P
  have hAP : JointlySmoothCcTensorFamily (I := I) g 0 2 S AP := by
    simpa only [AP] using JointlySmoothCcTensorFamily.comp (I := I) (M := M)
      (a := 0) (b := 2) (c := 2) g hA hP
  have hpath := path_inner_point (I := I) (M := M) g V
    (iteratedCovGrad (I := I) g 0 2 2 U) AP Z S hS hSI hAP hZ
    (fun t x => by
      simpa only [AP, A, Z, operatorFieldComposition_zero_eq_operatorFieldApply] using
        ricciDeTurckTopOrderBilinearPairing_pointwise (I := I) (M := M) g T P U V
          hdelta hdeltaZ qA qB q epsilon t x)
  have happ := pathIntegralCoeffField_comp_right g A P S hS hSI hA
  rw [ricciDeTurckTopOrderPathIntegralCoefficient, ricciDeTurckTopOrderPathIntegralAdjoint]
  rw [operatorFieldComposition_zero_eq_operatorFieldApply] at happ
  rw [happ]
  exact hpath

end IntrinsicSpectral
end RicciFlow
end PDE
end DifferentialGeometry
