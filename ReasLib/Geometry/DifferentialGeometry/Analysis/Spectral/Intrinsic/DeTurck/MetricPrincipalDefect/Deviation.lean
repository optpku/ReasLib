/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalCometric.Extraction
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.MetricPrincipalDefect.Defs
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.InverseMetricDifferenceCoefficient
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Permutation.SymmetricCoefficientBounds

open DifferentialGeometry.TensorMetric (
  riemannianFiberNormSq riemannianFiberNormSq_add_le riemannianFiberNormSq_sub_le)

noncomputable section

open Bundle Manifold Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.PDE.DeTurck.RicciLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.Connection

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem traceHessianCoeff_eq_reindex (g g₁ : SmoothRiemannianMetric I M) :
    traceHessianCoeff g g₁ =
      reindexCoefficientInputSlots g 4 2 (pureTrace g g₁ 2) traceHessianSlotPerm := by
  apply DifferentialGeometry.Integral.L2.SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [traceHessianCoeff_toSection, reindexCoefficientInputSlots_toSection, pureTrace_toSection,
    traceHessianFib_eq_reindex]

/-- The difference between the principal symbol and its pure trace is a
sum of four permutations, two with each sign. The argument is any trace
tensor, in particular a difference of traces. -/
def principalSymbolCorrection (g : SmoothRiemannianMetric I M) (D : SmoothCcTensor g 4 2) :
    SmoothCcTensor g 4 2 :=
  let H := reindexCoefficientInputSlots g 4 2 D traceHessianSlotPerm
  reindexCoefficientInputSlots g 4 2 H (traceHessianSlotPerm⁻¹ * deTurckLieSecondOrderDivSlotPermA) +
    reindexCoefficientInputSlots g 4 2 H (traceHessianSlotPerm⁻¹ * deTurckLieSecondOrderDivSlotPermAT) -
    (reindexCoefficientInputSlots g 4 2 D koszulDoubleTraceSlotPerm +
      reindexCoefficientInputSlots g 4 2
        (rsDomDomCongrSection g 4 2 (Equiv.swap (0 : Fin 2) 1) D) koszulDoubleTraceSlotPerm)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem deTurckMetricPrincipalDefectTotal_eq_correction_add_trace
    (g g₁ : SmoothRiemannianMetric I M) :
    deTurckMetricPrincipalDefectTotal g g₁ =
      principalSymbolCorrection g (pureTrace g g₁ 2) + pureTrace g g₁ 2 := by
  rw [deTurckMetricPrincipalDefectTotal_eq_reindex, traceHessianCoeff_eq_reindex,
    ricciDeTurckPrincipalCoefficient_add_self_eq_reindex, principalSymbolCorrection]
  abel

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem principalSymbolCorrection_sub
    (g : SmoothRiemannianMetric I M) (D F : SmoothCcTensor g 4 2) :
    principalSymbolCorrection g (D - F) =
      principalSymbolCorrection g D - principalSymbolCorrection g F := by
  simp only [principalSymbolCorrection, reindexCoefficientInputSlots_sub, rsDomDomCongr_sub]
  abel

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
/-- A permutation preserves the norm at every order, hence the correction
has operator norm at most four, independently of the dimension. -/
theorem sqrt_fiberNormSq_principalSymbolCorrection_le
    (g : SmoothRiemannianMetric I M) (D : SmoothCcTensor g 4 2) (i : ℕ) (x : M) :
    Real.sqrt (riemannianFiberNormSq g 4 (2 + i) x
      ((iteratedCovGrad g 4 2 i (principalSymbolCorrection g D)).toSection x)) ≤
    4 * Real.sqrt (riemannianFiberNormSq g 4 (2 + i) x
      ((iteratedCovGrad g 4 2 i D).toSection x)) := by
  let J (A : SmoothCcTensor g 4 2) := (iteratedCovGrad g 4 2 i A).toSection x
  let N (A : SmoothCcTensor g 4 2) := Real.sqrt (riemannianFiberNormSq g 4 (2 + i) x (J A))
  have hadd (A B) : N (A + B) ≤ N A + N B := by
    dsimp only [N, J]
    rw [iteratedCovGrad_add, SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply]
    exact sqrt_riemannianFiberNormSq_add_le g _ _ x _ _
  have hsub (A B) : N (A - B) ≤ N A + N B := by
    dsimp only [N, J]
    rw [iteratedCovGrad_sub, SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply]
    exact sqrt_riemannianFiberNormSq_sub_le g _ _ x _ _
  have hperm (A σ) : N (reindexCoefficientInputSlots g 4 2 A σ) = N A :=
    congrArg Real.sqrt (riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq
      g 4 2 A σ i x)
  have hswap : N (reindexCoefficientInputSlots g 4 2
      (rsDomDomCongrSection g 4 2 (Equiv.swap (0 : Fin 2) 1) D) koszulDoubleTraceSlotPerm) = N D :=
    congrArg Real.sqrt (riemannianFiberNormSq_iteratedCovGrad_rsDomDomCongr_both_eq
      g 4 2 koszulDoubleTraceSlotPerm (Equiv.swap (0 : Fin 2) 1) D i x)
  change N (principalSymbolCorrection g D) ≤ 4 * N D
  unfold principalSymbolCorrection
  refine (hsub _ _).trans ((add_le_add (hadd _ _) (hadd _ _)).trans_eq ?_)
  rw [hswap]
  simp only [hperm]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
/-- Two arbitrary comparison metrics enter only through the difference
of their traces. The same factor works at every derivative order. -/
theorem principalDefect_sub_fiberNormSq_le_trace_sub
    (g g₁ g₂ : SmoothRiemannianMetric I M) (i : ℕ) (x : M) :
    riemannianFiberNormSq g 4 (2 + i) x ((iteratedCovGrad g 4 2 i
      (deTurckMetricPrincipalDefectTotal g g₁ - deTurckMetricPrincipalDefectTotal g g₂)).toSection x) ≤
    25 * riemannianFiberNormSq g 4 (2 + i) x ((iteratedCovGrad g 4 2 i
      (pureTrace g g₁ 2 - pureTrace g g₂ 2)).toSection x) := by
  rw [deTurckMetricPrincipalDefectTotal_eq_correction_add_trace,
    deTurckMetricPrincipalDefectTotal_eq_correction_add_trace,
    add_sub_add_comm, ← principalSymbolCorrection_sub,
    iteratedCovGrad_add, SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply]
  refine (riemannianFiberNormSq_add_le_sq_sqrt g _ _ x _ _).trans ?_
  set D := pureTrace g g₁ 2 - pureTrace g g₂ 2
  refine (pow_le_pow_left₀ (by positivity)
    (add_le_add_left (sqrt_fiberNormSq_principalSymbolCorrection_le g D i x) _) 2).trans_eq ?_
  rw [show ∀ z : ℝ, (4 * z + z) ^ 2 = 25 * z ^ 2 by intro z; ring,
    Real.sq_sqrt (riemannianFiberNormSq_nonneg g _ _ x _)]

omit [NeZero (Module.finrank ℝ E)] in
theorem principalDefect_sub_covariantJetNormSq_le_trace_sub
    (g g₁ g₂ : SmoothRiemannianMetric I M) (m : ℕ) :
    covariantJetNormSq g m
      (deTurckMetricPrincipalDefectTotal g g₁ - deTurckMetricPrincipalDefectTotal g g₂) ≤
      25 * covariantJetNormSq g m (pureTrace g g₁ 2 - pureTrace g g₂ 2) :=
  covariantJetNormSq_le_of_pointwise_iteratedCovGrad_le g _ _
    (principalDefect_sub_fiberNormSq_le_trace_sub g g₁ g₂) m

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
/-- The two ordered Hessian traces and the doubled Ricci symbol control the
defect in any permutation-invariant squared norm. Both metrics may vary. -/
theorem deTurckMetricPrincipalDefectTotal_sub_le
    (g g₁ g₂ : SmoothRiemannianMetric I M) (N : SmoothCcTensor g 4 2 → ℝ)
    (hadd : ∀ A B, N (A + B) ≤ 2 * N A + 2 * N B)
    (hsub : ∀ A B, N (A - B) ≤ 2 * N A + 2 * N B)
    (hperm : ∀ A σ, N (reindexCoefficientInputSlots g 4 2 A σ) = N A) :
    N (deTurckMetricPrincipalDefectTotal g g₁ - deTurckMetricPrincipalDefectTotal g g₂) ≤
      8 * N (traceHessianCoeff g g₁ - traceHessianCoeff g g₂) +
      8 * N (ricciDeTurckPrincipalCoefficient g g₁ - ricciDeTurckPrincipalCoefficient g g₂) := by
  let D := traceHessianCoeff g g₁ - traceHessianCoeff g g₂
  let R := ricciDeTurckPrincipalCoefficient g g₁ - ricciDeTurckPrincipalCoefficient g g₂
  let σ := traceHessianSlotPerm⁻¹ * deTurckLieSecondOrderDivSlotPermA
  let τ := traceHessianSlotPerm⁻¹ * deTurckLieSecondOrderDivSlotPermAT
  have he : deTurckMetricPrincipalDefectTotal g g₁ - deTurckMetricPrincipalDefectTotal g g₂ =
      reindexCoefficientInputSlots g 4 2 D σ + reindexCoefficientInputSlots g 4 2 D τ -
      (R + R) := by
    dsimp only [D, R]
    rw [deTurckMetricPrincipalDefectTotal_eq_reindex, deTurckMetricPrincipalDefectTotal_eq_reindex,
      reindexCoefficientInputSlots_sub, reindexCoefficientInputSlots_sub]
    dsimp only [σ, τ]
    abel
  rw [he]
  refine (hsub _ _).trans ?_
  have h := hadd (reindexCoefficientInputSlots g 4 2 D σ)
    (reindexCoefficientInputSlots g 4 2 D τ)
  rw [hperm, hperm] at h
  change _ ≤ 8 * N D + 8 * N R
  linarith only [h, hadd R R]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem deTurckMetricPrincipalDefectTotal_deviation_riemannianFiberNormSq_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (CTH CR : ℝ) (x : M)
    (hTH : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
        ((traceHessianCoeff (I := I) (M := M) g₀ g₁
          - traceHessianCoeff (I := I) (M := M) g₀ g₀).toSection x) ≤
      CTH * riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
        ((inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁).toSection x))
    (hR : riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
        ((ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁
          - ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₀).toSection x) ≤
      CR * riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
        ((inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁).toSection x)) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
        ((deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₁
          - deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀ g₀).toSection x) ≤
      (8 * CTH + 8 * CR) * riemannianFiberNormSq (I := I) (M := M) g₀ 2 2 x
        ((inverseMetricDifferenceSlotCoefficient (I := I) g₀ g₁).toSection x) := by
  let N (A : SmoothCcTensor g₀ 4 2) := riemannianFiberNormSq g₀ 4 2 x (A.toSection x)
  have h := deTurckMetricPrincipalDefectTotal_sub_le g₀ g₁ g₀ N
    (by
      intro A B
      simp only [N, SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply]
      exact riemannianFiberNormSq_add_le g₀ 4 2 x _ _)
    (by
      intro A B
      simp only [N, SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply]
      exact riemannianFiberNormSq_sub_le g₀ 4 2 x _ _)
    (by
      intro A σ
      dsimp only [N]
      rw [reindexCoefficientInputSlots_toSection]
      exact riemannianFiberNormSq_reindexCoefficientInputSlotsFiber g₀ 4 2 x σ
        (show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from A.toSection x))
  dsimp only [N] at h
  linarith only [h, hTH, hR]

omit [NeZero (Module.finrank ℝ E)] in
theorem covariantJetNormSq_principalSymbolCorrection_le
    (g : SmoothRiemannianMetric I M) (D : SmoothCcTensor g 4 2) (n : ℕ) :
    covariantJetNormSq g n (principalSymbolCorrection g D) ≤ 16 * covariantJetNormSq g n D := by
  refine covariantJetNormSq_le_of_pointwise_iteratedCovGrad_le g _ _ (fun i x => ?_) n
  have h := pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (sqrt_fiberNormSq_principalSymbolCorrection_le g D i x) 2
  rw [Real.sq_sqrt (riemannianFiberNormSq_nonneg g _ _ x _),
    mul_pow, Real.sq_sqrt (riemannianFiberNormSq_nonneg g _ _ x _)] at h
  norm_num at h
  exact h

/-- The norm cost of two extra slots, one trace and the five permutations
in the full principal symbol. The bound is independent of the jet order. -/
def principalDefectJetC : ℝ := 25 * (Module.finrank ℝ E : ℝ) ^ 3

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
theorem principalDefectJetC_nonneg : 0 ≤ principalDefectJetC (E := E) := by
  unfold principalDefectJetC
  positivity

omit [SigmaCompactSpace M] in
theorem traceHessianCoeff_sub_riemannianFiberNormSq_le
    (g g₁ : SmoothRiemannianMetric I M) (i : ℕ) (x : M) :
    riemannianFiberNormSq g 4 (2 + i) x ((iteratedCovGrad g 4 2 i
      (traceHessianCoeff g g₁ - traceHessianCoeff g g)).toSection x) ≤
    (Module.finrank ℝ E : ℝ) ^ 3 * riemannianFiberNormSq g 2 (2 + i) x
      ((iteratedCovGrad g 2 2 i (inverseMetricDifferenceSlotCoefficient g g₁)).toSection x) := by
  rw [traceHessianCoeff_eq_reindex, traceHessianCoeff_eq_reindex,
    ← reindexCoefficientInputSlots_sub, riemannianFiberNormSq_iteratedCovGrad_reindexCoefficientInputSlots_eq]
  exact riemannianFiberNormSq_iteratedCovGrad_pureTrace_sub_le g g₁ 2 i x

omit [SigmaCompactSpace M] in
theorem principalDefect_riemannianFiberNormSq_le
    (g g₁ : SmoothRiemannianMetric I M) (i : ℕ) (x : M) :
    riemannianFiberNormSq g 4 (2 + i) x ((iteratedCovGrad g 4 2 i
      (deTurckMetricPrincipalDefectTotal g g₁ - deTurckMetricPrincipalDefectTotal g g)).toSection x) ≤
    principalDefectJetC (E := E) * riemannianFiberNormSq g 2 (2 + i) x
      ((iteratedCovGrad g 2 2 i (inverseMetricDifferenceSlotCoefficient g g₁)).toSection x) := by
  rw [principalDefectJetC, mul_assoc]
  exact (principalDefect_sub_fiberNormSq_le_trace_sub g g₁ g i x).trans
    (mul_le_mul_of_nonneg_left (riemannianFiberNormSq_iteratedCovGrad_pureTrace_sub_le g g₁ 2 i x) (by norm_num))

theorem covariantJetNormSq_deTurckMetricPrincipalDefectTotal_sub_le
    (g g₁ : SmoothRiemannianMetric I M) (n : ℕ) :
    covariantJetNormSq g n
      (deTurckMetricPrincipalDefectTotal g g₁ - deTurckMetricPrincipalDefectTotal g g) ≤
      principalDefectJetC (E := E) *
        covariantJetNormSq g n (inverseMetricDifferenceSlotCoefficient g g₁) :=
  covariantJetNormSq_le_of_pointwise_iteratedCovGrad_le g _ _
    (principalDefect_riemannianFiberNormSq_le g g₁) n

end DifferentialGeometry.Analysis.Spectral
