/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.OperatorField.HomFieldActionL2JetBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.ResidualField.GridWindow.Basic

noncomputable section

open Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Analysis.Sobolev

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Integral.L2 (SmoothCcTensor)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

omit [I.Boundaryless] in
theorem kernelContractionMonomialField_sub
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (G H : SmoothCcTensor g₀ 0 4) (σ : Equiv.Perm (Fin 4)) :
    decompositionKernelContractionMonomialField g₀ g₁ (G - H) σ =
      decompositionKernelContractionMonomialField g₀ g₁ G σ -
        decompositionKernelContractionMonomialField g₀ g₁ H σ := by
  simp only [decompositionKernelContractionMonomialField_eq_movingMetricPairTraceOperator_comp,
    domDomCongrSection_sub, slotExtendIter_sub, rsDomDomCongr_sub,
    operatorFieldComposition_sub_right]

theorem exists_decompositionKernelContractionMonomialField_covariantJetNormSq_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (m : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (G : SmoothCcTensor g₀ 0 4) (σ : Equiv.Perm (Fin 4)),
      covariantJetNormSq (I := I) (M := M) g₀ m
          (decompositionKernelContractionMonomialField (I := I) (M := M) g₀ g₁ G σ) ≤
        K * covariantJetNormSq (I := I) (M := M) g₀ m G := by
  obtain ⟨C, hC, hcomp⟩ :=
    exists_operatorFieldComposition_covariantJetNormSq_le (I := I) (M := M) g₀ 6 2
      (cometricDoublePairTraceCoefficient g₀ g₁) m
  refine ⟨C * (Module.finrank ℝ E : ℝ) ^ 2, mul_nonneg hC (sq_nonneg _), ?_⟩
  intro G σ
  rw [decompositionKernelContractionMonomialField_eq_movingMetricPairTraceOperator_comp]
  refine (hcomp 2 _).trans ?_
  rw [covariantJetNormSq_rsDomDomCongrSection, mul_assoc C]
  apply mul_le_mul_of_nonneg_left _ hC
  refine (covariantJetNormSq_slotExtendIter_le g₀ 0 4 2 _).trans ?_
  rw [covariantJetNormSq_domDomCongrSection]

end DifferentialGeometry.Analysis.Sobolev
