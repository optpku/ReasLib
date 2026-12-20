/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Permutation.SymmetricCoefficientBounds
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.SlotPairing
import ReasLib.Algebra.BigOperators.Tuple
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.ChartRicciDerivative
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.LinearizedChristoffel
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CoefficientFields
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference.Coefficients
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference.Bounds.Coefficients
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CorrectionFields.TameEnvelope
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.MetricPerturbation.InverseMetricFibreBound

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq_eq_sum_component_sq_of_basis
  coframeS coframeS_apply fiberNormSqComponent
  riemannianFiberNormSq riemannianFiberNormSq_eq_tensorInnerPointwise
  tensorInnerPointwise_smul_left tensorInnerPointwise_smul_right)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory intervalIntegral
open scoped Manifold Topology ContDiff BigOperators Matrix Interval

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private abbrev tangentModel (x : M) (v : TangentSpace I x) : E :=
  tangentSpaceModelContinuousLinearEquiv (I := I) x v

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem fiberNormSqComponent_ricciDeTurckPrincipalCoefficient
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) {n : ℕ} (e : Fin n → TangentSpace I x)
    (horth : ∀ a b, g₀.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0)
    (a b c d : Fin n) (J : Fin 2 → Fin n) :
    let f := fun y => g₀.inner x (e a)
      (Geometry.Operator.metricSharp (I := I) g₁ x (g₀.inner x (e y)).toLinearMap)
    fiberNormSqComponent g₀ x 4 2 (TensorRSSpace.ofCLM (ricciDeTurckPrincipalCoefficientAtPoint g₁ x))
      n e ![a,b,c,d] J =
    (1 / 2 : ℝ) * ((if ![b,c] = J then f d else 0) +
      (if ![c,b] = J then f d else 0) - (if ![c,d] = J then f b else 0)) := by
  classical
  let K : Fin 4 → Fin n := ![a,b,c,d]
  let T := cometricDoubleTraceFib g₁ 2 x
  let U := reindexCoefficientInputSlotsFiber (I := I) 4 2 koszulDoubleTraceSlotPerm x T
  let σ := Equiv.swap (0 : Fin 2) 1
  let X (A : Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x) (J : Fin 2 → Fin n) :=
    fiberNormSqComponent g₀ x 4 2 (show TensorRSSpace 4 2 I x from A) n e K J
  have hread (A : Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x) (J : Fin 2 → Fin n) :
      X A J = Tensor0SSpace.toModel (A (coframeS g₀ x 4 e K))
        (fun k => tangentModel (I := I) x (e (J k))) := by rfl
  have he : X (ricciDeTurckPrincipalCoefficientAtPoint g₁ x) J =
      (1 / 2 : ℝ) * (X U J + X U (J ∘ σ) - X T J) := by
    simp only [hread, U, T, ricciDeTurckPrincipalCoefficientFiber_toModel,
      reindexCoefficientInputSlotsFiber_apply, cometricDoubleTraceFib_toModel,
      Tensor0SSpace.toModel_ofModel]
    rw [ricciPrincipalCoefficientDoubleTraceModel, smul_apply, smul_apply, smul_eq_mul]
    congr 1
  have hperm : (fun i => K (koszulDoubleTraceSlotPerm.symm i)) = ![a,d,b,c] := by
    funext i
    fin_cases i <;> rfl
  have hU (j : Fin 2 → Fin n) : X U j =
      if ![b,c] = j then g₀.inner x (e a)
        (Geometry.Operator.metricSharp (I := I) g₁ x (g₀.inner x (e d)).toLinearMap) else 0 := by
    unfold X U
    rw [fiberNormSqComponent_reindexCoefficientInputSlotsFiber, hperm]
    exact fiberNormSqComponent_cometricDoubleTraceFib_orthonormal g₀ g₁ 2 x e horth a d ![b,c] j
  have hT := fiberNormSqComponent_cometricDoubleTraceFib_orthonormal g₀ g₁ 2 x e horth a b ![c,d] J
  have hswap : ![b,c] = J ∘ σ ↔ ![c,b] = J := by
    constructor <;> intro h <;> funext i
    · fin_cases i
      · exact congrFun h 1
      · exact congrFun h 0
    · rw [← h]
      fin_cases i <;> rfl
  rw [hU, hU, if_congr hswap rfl rfl] at he
  exact he.trans (by rw [show X T J = _ from hT])

/-- Orthogonal input pairs in the two Koszul contractions, including the
cross terms where the output indices coincide. -/
private theorem sum_sq_ricci_slots {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X Y Z : ι) (u v : ℝ) :
    ∑ j : ι, ((1 / 2 : ℝ) * ((if X = j then u else 0) +
      (if Y = j then u else 0) - (if Z = j then v else 0))) ^ 2 =
      (1 / 4 : ℝ) * (2 * u ^ 2 + v ^ 2 + 2 * (if X = Y then u ^ 2 else 0)
        - 2 * (if X = Z then u * v else 0) - 2 * (if Y = Z then u * v else 0)) := by
  have dot (A B : ι) (a b : ℝ) :
      ∑ j, (if A = j then a else 0) * (if B = j then b else 0) =
        if A = B then a * b else 0 := by
    simp [ite_mul]
  have sq (A : ι) (a : ℝ) : ∑ j, (if A = j then a else 0) ^ 2 = a ^ 2 := by
    simp [ite_pow]
  let a (j : ι) := if X = j then u else 0
  let b (j : ι) := if Y = j then u else 0
  let c (j : ι) := if Z = j then v else 0
  calc
    _ = (1 / 4 : ℝ) * ∑ j : ι, (a j ^ 2 + b j ^ 2 + c j ^ 2 + 2 * (a j * b j)
        - 2 * (a j * c j) - 2 * (b j * c j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold a b c
      ring
    _ = _ := by
      simp only [a, b, c, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, sq, dot, ← pow_two]
      ring

private theorem sum_sq_ricci_row {n : ℕ} (f : Fin n → ℝ) :
    (∑ b, ∑ c, ∑ d, ∑ J : Fin 2 → Fin n,
      ((1 / 2 : ℝ) * ((if ![b, c] = J then f d else 0) +
        (if ![c, b] = J then f d else 0) - (if ![c, d] = J then f b else 0))) ^ 2) =
    ((3 * (n : ℝ) ^ 2 - 2) / 4) * ∑ b, (f b) ^ 2 := by
  let S := ∑ b, (f b) ^ 2
  have hstep (b c : Fin n) :
      (∑ d, ∑ J : Fin 2 → Fin n, ((1 / 2 : ℝ) * ((if ![b, c] = J then f d else 0) +
        (if ![c, b] = J then f d else 0) - (if ![c, d] = J then f b else 0))) ^ 2) =
      (1 / 4 : ℝ) * (2 * S + n * (f b) ^ 2 + (if b = c then 2 * (S - (f b) ^ 2) else 0)
        - 2 * (f b) ^ 2) := by
    have pair (i j k l : Fin n) : ![i, j] = ![k, l] ↔ i = k ∧ j = l := by
      constructor
      · intro h
        exact ⟨congrFun h 0, congrFun h 1⟩
      · rintro ⟨rfl, rfl⟩
        rfl
    simp_rw [sum_sq_ricci_slots, pair]
    by_cases h : b = c
    · subst c
      simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, S]
      ring
    · simp [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, S]
      ring
  simp_rw [hstep]
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, S]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The two Koszul contractions and the negative trace contribute three
squared terms. Their cross terms remove twice the cometric norm. -/
theorem riemannianFiberNormSq_ricciDeTurckPrincipalCoefficientFiber_eq
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    riemannianFiberNormSq g₀ 4 2 x (TensorRSSpace.ofCLM (ricciDeTurckPrincipalCoefficientAtPoint g₁ x)) =
      ((3 * (Module.finrank ℝ E : ℝ) ^ 2 - 2) / 4) *
        riemannianFiberNormSq g₀ 2 0 x
          (show TensorRSSpace 2 0 I x from cometricDoubleTraceFib g₁ 0 x) := by
  obtain ⟨n, e, bse, hn, hbse, horth, _, _, _⟩ :=
    DifferentialGeometry.TensorMetric.exists_tangent_orthonormalBasisRS_with_norm_sum g₀ 4 2 x
  change n = Module.finrank ℝ E at hn
  rw [riemannianFiberNormSq_eq_sum_component_sq_of_basis g₀ 4 2 x _ e bse hn hbse horth,
    riemannianFiberNormSq_cometricDoubleTraceFib_eq g₀ g₁ 0 x e bse hn hbse horth,
    pow_zero, one_mul, ← hn, Fintype.sum_fin_four, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [fiberNormSqComponent_ricciDeTurckPrincipalCoefficient g₀ g₁ x e horth]
  exact sum_sq_ricci_row (fun y => g₀.inner x (e a)
    (Geometry.Operator.metricSharp (I := I) g₁ x (g₀.inner x (e y)).toLinearMap))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The Ricci symbol has no larger norm than the pure Hessian trace for
every pair of metrics, without any smallness assumption. -/
theorem riemannianFiberNormSq_ricciDeTurckPrincipalCoefficientFiber_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    riemannianFiberNormSq g₀ 4 2 x (TensorRSSpace.ofCLM (ricciDeTurckPrincipalCoefficientAtPoint g₁ x)) ≤
      riemannianFiberNormSq g₀ 4 2 x (show TensorRSSpace 4 2 I x from cometricDoubleTraceFib g₁ 2 x) := by
  obtain ⟨n, e, bse, hn, hbse, horth, _, _, _⟩ :=
    DifferentialGeometry.TensorMetric.exists_tangent_orthonormalBasisRS_with_norm_sum g₀ 4 2 x
  change n = Module.finrank ℝ E at hn
  rw [riemannianFiberNormSq_ricciDeTurckPrincipalCoefficientFiber_eq,
    riemannianFiberNormSq_cometricDoubleTraceFib_eq g₀ g₁ 0 x e bse hn hbse horth,
    riemannianFiberNormSq_cometricDoubleTraceFib_eq g₀ g₁ 2 x e bse hn hbse horth,
    pow_zero, one_mul, ← hn]
  exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (n : ℝ)])
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
/-- Parseval removes one dimension factor from the componentwise trace bound. -/
theorem riemannianFiberNormSq_cometricDoubleTraceFib_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (p : ℕ)
    (h : ∀ y : M, TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + h y v w)
    {δ : ℝ} (hδ_lt : δ < 1) (hδ_nn : 0 ≤ δ)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ h δ) (x : M) :
    riemannianFiberNormSq g₀ (p + 2) p x
        (show TensorRSSpace (p + 2) p I x from cometricDoubleTraceFib g₁ p x) ≤
      (Module.finrank ℝ E : ℝ) ^ (p + 1) * (1 / (1 - δ)) ^ 2 := by
  obtain ⟨n, e, bse, hn, hbse, horth, hpars, _, _⟩ :=
    DifferentialGeometry.TensorMetric.exists_tangent_orthonormalBasisRS_with_norm_sum g₀ (p + 2) p x
  change n = Module.finrank ℝ E at hn
  rw [riemannianFiberNormSq_cometricDoubleTraceFib_eq g₀ g₁ p x e bse hn hbse horth,
    Finset.sum_comm, ← hn, pow_succ, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => (1 / (1 - δ)) ^ 2) ?_).trans_eq ?_
  · intro b _
    rw [hpars, ← inverseMetricSharpFib_g0FlatCLM_eq_metricSharp]
    have hnorm := norm_inverseMetricSharpFib_g0Flat_le g₀ g₁ h htie hδ_lt hδ_nn hδ x (e b)
    rw [horth, ite_eq_left rfl, Real.sqrt_one, mul_one] at hnorm
    exact (Real.sqrt_le_iff.mp hnorm).2
  · simp

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem traceHessianFib_eq_reindex (g : SmoothRiemannianMetric I M) (x : M) :
    traceHessianFib g x =
      reindexCoefficientInputSlotsFiber (I := I) 4 2 traceHessianSlotPerm x
        (cometricDoubleTraceFib g 2 x) := by
  apply ContinuousLinearMap.ext
  intro D
  rw [reindexCoefficientInputSlotsFiber_apply, traceHessianFib,
    ContinuousLinearMap.comp_apply, domDomCongrFib_apply]

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
