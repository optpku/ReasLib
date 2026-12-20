/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.LieCorrection.TameBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.ApplicationJets
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold DifferentialGeometry.Tensor0SBundle ContinuousLinearMap
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open LieCorrectionZeroFiberOperators
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem lieCorrectionZeroNEndoSec_sub_insert_eq_lieCorrectionZeroCdVField_sub
    (g₀ g₁ gB : SmoothRiemannianMetric I M) :
    slotInsertEndoCc (I := I) (M := M) g₀ 0
        (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ gB -
          lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g₀) =
      lieCorrectionZeroCdVField (I := I) (M := M) g₀ g₁ g₀ -
        lieCorrectionZeroCdVField (I := I) (M := M) g₀ g₁ gB := by
  rw [slotInsertEndoCc_sub (I := I) (M := M) g₀ 0,
    lieCorrectionZero_NEndoIns_decomp (I := I) (M := M) g₀ g₁ gB,
    lieCorrectionZero_NEndoIns_decomp (I := I) (M := M) g₀ g₁ g₀]
  abel

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
theorem lieCorrectionZeroInsertionField_sub_eq_nEndoInsert
    (g₀ g₁ gB : SmoothRiemannianMetric I M) :
    lieCorrectionZeroInsertionField (I := I) (M := M) g₀ g₁ gB -
        lieCorrectionZeroInsertionField (I := I) (M := M) g₀ g₁ g₀ =
      slotInsertEndoCc (I := I) (M := M) g₀ 1
          (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ gB -
            lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g₀)
        + reindexCoefficientInputSlots (I := I) (M := M) g₀ 2 2
            (rsDomDomCongrSection (I := I) (M := M) g₀ 2 2
              (Equiv.swap (0 : Fin 2) 1)
              (slotInsertEndoCc (I := I) (M := M) g₀ 1
                (lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ gB -
                  lieCorrectionZeroNEndoSec (I := I) (M := M) g₀ g₁ g₀)))
            (Equiv.swap (0 : Fin 2) 1) := by
  rw [slotInsertEndoCc_sub (I := I) (M := M) g₀ 1,
    rsDomDomCongr_sub g₀ 2 2 (Equiv.swap (0 : Fin 2) 1),
    reindexCoefficientInputSlots_sub (I := I) (M := M) g₀]
  change (_ + _) - (_ + _) = _
  abel

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem lieCorrectionZeroVFlat_sub_eq_trace_comp_kappa_sub
    (g₀ g₁ gB : SmoothRiemannianMetric I M) :
    lieCorrectionZeroVFlat (I := I) (M := M) g₀ g₁ g₀ -
        lieCorrectionZeroVFlat (I := I) (M := M) g₀ g₁ gB =
      ccOperatorFieldComp (I := I) (M := M) g₀ 0 3 1
        (pureTrace g₀ g₁ 1)
        (metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ g₀ -
          metricConnectionDifferenceLoweredCoefficient (I := I) (M := M) g₀ g₁ gB) := by
  rw [operatorFieldComposition_sub_right]
  rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem lieCorrectionZeroIVField_sub_eq_trace_comp_slotExtend_vflat_sub
    (g₀ g₁ gB : SmoothRiemannianMetric I M) :
    lieCorrectionZeroIVField (I := I) (M := M) g₀ g₁ g₀ -
        lieCorrectionZeroIVField (I := I) (M := M) g₀ g₁ gB =
      ccOperatorFieldComp (I := I) (M := M) g₀ 2 3 1
        (reindexedPureTrace g₀ g₁ 1 lieCorrectionZeroIVPerm)
        (slotExtendIter (I := I) (M := M) g₀ 0 1 2
          (lieCorrectionZeroVFlat (I := I) (M := M) g₀ g₁ g₀ -
            lieCorrectionZeroVFlat (I := I) (M := M) g₀ g₁ gB)) := by
  rw [slotExtendIter_sub, operatorFieldComposition_sub_right]
  rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem lieCorrectionZeroCdVField_sub_eq_comp_connectionDifference
    (g₀ g₁ gB : SmoothRiemannianMetric I M) :
    lieCorrectionZeroCdVField (I := I) (M := M) g₀ g₁ g₀ -
        lieCorrectionZeroCdVField (I := I) (M := M) g₀ g₁ gB =
      ccOperatorFieldComp (I := I) (M := M) g₀ 1 2 1
        (lieCorrectionZeroIVField (I := I) (M := M) g₀ g₁ g₀ -
          lieCorrectionZeroIVField (I := I) (M := M) g₀ g₁ gB)
        (connectionDifferenceSection (I := I) g₁ g₀) := by
  rw [operatorFieldComposition_sub_left]
  rfl

end DifferentialGeometry.Analysis.Spectral

end
