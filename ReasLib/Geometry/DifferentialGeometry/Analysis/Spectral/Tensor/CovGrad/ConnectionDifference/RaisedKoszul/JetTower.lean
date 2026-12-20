/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Evaluation
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.FiberNorm.CovariantDerivativeFrameSum
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.CovariantOrderFibreNormBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.RaisedKoszul.ParallelRaiseJetBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.CometricRaiseCovariantDerivative

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq_eq_sum_component_sq_of_basis)

open DifferentialGeometry.TensorMetric (coframeS
  exists_tangent_orthonormalBasisRS_with_norm_sum fiberNormSqComponent riemannianFiberNormSq)
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.MetricRealization (ccTensorBilinSymm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma fiberNormSqComponent_sq_le_riemannianFiberNormSq
    (g₀ : SmoothRiemannianMetric I M) (r s : ℕ) (x : M) (S : TensorRSSpace r s I x)
    {n : ℕ} (e : Fin n → TangentSpace I x) (hn : n = Module.finrank ℝ E)
    (horth : ∀ a b : Fin n, g₀.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0)
    (K : Fin r → Fin n) (J : Fin s → Fin n) :
    (fiberNormSqComponent (I := I) (M := M) g₀ x r s S n e K J) ^ 2 ≤
      riemannianFiberNormSq (I := I) (M := M) g₀ r s x S := by
  classical
  rw [_root_.DifferentialGeometry.Analysis.Sobolev.Tensor.riemannianFiberNormSq_eq_sum_fiberNormSqComponent_sq_of_orthonormalFrame (I := I) (M := M) g₀ r s x S e hn horth]
  calc (fiberNormSqComponent (I := I) (M := M) g₀ x r s S n e K J) ^ 2
      ≤ ∑ J' : Fin s → Fin n,
          (fiberNormSqComponent (I := I) (M := M) g₀ x r s S n e K J') ^ 2 :=
        Finset.single_le_sum (fun J' _ => sq_nonneg _) (Finset.mem_univ J)
    _ ≤ ∑ K' : Fin r → Fin n, ∑ J' : Fin s → Fin n,
          (fiberNormSqComponent (I := I) (M := M) g₀ x r s S n e K' J') ^ 2 :=
        Finset.single_le_sum
          (fun K' _ => Finset.sum_nonneg (fun J' _ => sq_nonneg _)) (Finset.mem_univ K)

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma fiberNormSqComponent_cometricRaiseSlot0Field_eq
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (x : M) (S : SmoothCcTensor g₀ 0 (s + 2))
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (K : Fin 1 → Fin n) (J : Fin (s + 1) → Fin n) :
    fiberNormSqComponent (I := I) (M := M) g₀ x 1 (s + 1)
        ((cometricRaiseSlot0Field (I := I) (M := M) g₀ s S).toSection x) n e K J =
      fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 2)
        (S.toSection x) n e (fun k => k.elim0) (Fin.cons (K 0) J) := by
  classical
  set D : Tensor0SSpace (s + 2) I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (s + 2) I x from S.toSection x)
      (unitTensor (I := I) (M := M) x) with hD
  have hLHS : fiberNormSqComponent (I := I) (M := M) g₀ x 1 (s + 1)
        ((cometricRaiseSlot0Field (I := I) (M := M) g₀ s S).toSection x) n e K J =
      Tensor0SSpace.toModel D
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (e (K 0)))
          (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J k)))) := by
    rw [show fiberNormSqComponent (I := I) (M := M) g₀ x 1 (s + 1)
          ((cometricRaiseSlot0Field (I := I) (M := M) g₀ s S).toSection x) n e K J =
        (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace (s + 1) I x from
            (cometricRaiseSlot0Field (I := I) (M := M) g₀ s S).toSection x)
          (coframeS (I := I) (M := M) g₀ x 1 e K)
          (fun k => e (J k)) from rfl]
    rw [TensorMetric.coframeS_one_eq_g0FlatCLM (I := I) (M := M) g₀ x e K]
    rw [cometricRaiseSlot0Field_toSection]
    rw [cometricRaiseSlot0Fib_clm_apply (I := I) g₀ s x D (g0FlatCLM (I := I) g₀ x (e (K 0)))]
    rw [inverseMetricSharpFib_g0FlatCLM (I := I) g₀ x (e (K 0))]
    rw [show (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) (s + 1) x (e (K 0)) D
            (fun k => e (J k)) : ℝ) =
        Tensor0SSpace.toModel
          (Tensor0SBundle.interiorProduct (𝕜 := ℝ) (I := I) (s + 1) x (e (K 0)) D)
          (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J k))) from
      (Tensor0SSpace.toModel_apply_tangent _ _).symm]
    rw [Tensor0SBundle.toModel_interiorProduct_apply (I := I) (M := M) (s + 1) x (e (K 0)) D
      (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J k)))]
  have hRHS : fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 2)
        (S.toSection x) n e (fun k => k.elim0) (Fin.cons (K 0) J) =
      Tensor0SSpace.toModel D
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (e (K 0)))
          (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (e (J k)))) := by
    rw [fiberNormSqComponent_eq_unitModel (I := I) (M := M) g₀ (s + 2) x S e
      (fun k => k.elim0) (Fin.cons (K 0) J)]
    congr 1
    funext k
    exact Fin.cases rfl (fun _ => rfl) k
  rw [hLHS, hRHS]

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_cometricRaiseSlot0Field_eq
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (x : M) (S : SmoothCcTensor g₀ 0 (s + 2)) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 1 (s + 1) x
        ((cometricRaiseSlot0Field (I := I) (M := M) g₀ s S).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 (s + 2) x (S.toSection x) := by
  classical
  obtain ⟨n, e, bse, hn, hbse, horth, _hpars, _hrepr, _hsum⟩ :=
    exists_tangent_orthonormalBasisRS_with_norm_sum (I := I) (M := M) g₀ 0 2 x
  have hnE : n = Module.finrank ℝ E := by rw [hn]; rfl
  rw [riemannianFiberNormSq_eq_sum_component_sq_of_basis g₀ 1 (s + 1) x
    ((cometricRaiseSlot0Field (I := I) (M := M) g₀ s S).toSection x) e bse hnE hbse horth]
  rw [riemannianFiberNormSq_eq_sum_component_sq_of_basis g₀ 0 (s + 2) x
    (S.toSection x) e bse hnE hbse horth]
  rw [show (∑ K : Fin 1 → Fin n, ∑ J : Fin (s + 1) → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x 1 (s + 1)
          ((cometricRaiseSlot0Field (I := I) (M := M) g₀ s S).toSection x) n e K J) ^ 2) =
      ∑ K : Fin 1 → Fin n, ∑ J : Fin (s + 1) → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 2)
          (S.toSection x) n e (fun k => k.elim0) (Fin.cons (K 0) J)) ^ 2 from by
    refine Finset.sum_congr rfl (fun K _ => Finset.sum_congr rfl (fun J _ => ?_))
    rw [fiberNormSqComponent_cometricRaiseSlot0Field_eq (I := I) (M := M) g₀ s x S e K J]]
  rw [show (∑ K : Fin 0 → Fin n, ∑ L : Fin (s + 2) → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 2) (S.toSection x) n e K L) ^ 2) =
      ∑ L : Fin (s + 2) → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 2)
          (S.toSection x) n e (fun k => k.elim0) L) ^ 2 from by
    rw [Finset.sum_eq_single (fun k : Fin 0 => k.elim0)]
    · intro K' _ hK'
      exact absurd (Subsingleton.elim _ _) hK'
    · intro h0
      exact absurd (Finset.mem_univ _) h0]
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin n))
      (fun K : Fin 1 → Fin n => ∑ J : Fin (s + 1) → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 2)
          (S.toSection x) n e (fun k => k.elim0) (Fin.cons (K 0) J)) ^ 2)
      (fun k0 : Fin n => ∑ J : Fin (s + 1) → Fin n,
        (fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 2)
          (S.toSection x) n e (fun k => k.elim0) (Fin.cons k0 J)) ^ 2)
      (fun K => rfl)]
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (s + 2) => Fin n))
      (fun pr : Fin n × (Fin (s + 1) → Fin n) =>
        (fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 2)
          (S.toSection x) n e (fun k => k.elim0) (Fin.cons pr.1 pr.2)) ^ 2)
      (fun L : Fin (s + 2) → Fin n =>
        (fiberNormSqComponent (I := I) (M := M) g₀ x 0 (s + 2)
          (S.toSection x) n e (fun k => k.elim0) L) ^ 2)
      (fun pr => by simp only [Fin.consEquiv, Equiv.coe_fn_mk])]
  rw [Fintype.sum_prod_type]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma raisedKoszul_eq_cometricRaiseSlot0Field_koszulCovecCc
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w) :
    raisedKoszul (I := I) g₀ g₁ =
      cometricRaiseSlot0Field (I := I) (M := M) g₀ 1 (koszulCovecCc (I := I) g₀ T) := by
  apply Integral.L2.SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [raisedKoszul_toSection, cometricRaiseSlot0Field_toSection]
  apply tensorRSSpace_ext 1 2 x
  intro om
  apply ContinuousMultilinearMap.ext
  intro YZ
  change Tensor0SSpace.eval
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        raisedKoszulFib (I := I) g₀ g₁ x) om) YZ =
    Tensor0SSpace.eval
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        cometricRaiseSlot0Fib (I := I) g₀ 1 x
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
            (koszulCovecCc (I := I) g₀ T).toSection x)
              (unitTensor (I := I) (M := M) x))) om) YZ
  set u : TangentSpace I x := inverseMetricSharpFib (I := I) g₀ x om with hu
  set Δ : TangentSpace I x := PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (YZ 0) (YZ 1) with hΔ
  set D : Tensor0SSpace 3 I x :=
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
      (koszulCovecCc (I := I) g₀ T).toSection x) (unitTensor (I := I) (M := M) x) with hDdef
  have hLHS : Tensor0SSpace.eval
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        raisedKoszulFib (I := I) g₀ g₁ x) om) YZ =
      g₁.inner x Δ u := by
    rw [raisedKoszulFib_apply, Tensor0SSpace.eval_eq, raisedKoszulPairing_apply]
    set P : TangentSpace I x := raisedKoszulVec (I := I) g₀ g₁ x (YZ 0) (YZ 1) with hP
    have hLom : om (fun _ : Fin 1 => P) = g₀.inner x u P := by
      rw [← cotangentToDual_apply (I := I) (x := x) om P]
      rw [show cotangentToDual (I := I) (x := x) om P =
          cotangentToDualLinear (I := I) (x := x) om P from rfl]
      rw [← inverseMetricSharpFib_inner (I := I) g₀ x om P, hu]
    rw [hLom, g₀.symm x u P]
    have hPval : P = inverseMetricSharpFib (I := I) g₀ x (g0FlatCLM (I := I) g₁ x Δ) := by
      rw [hP, raisedKoszulVec_apply, hΔ]
    rw [hPval]
    rw [show g₀.inner x (inverseMetricSharpFib (I := I) g₀ x (g0FlatCLM (I := I) g₁ x Δ)) u =
        cotangentToDualLinear (I := I) (x := x) (g0FlatCLM (I := I) g₁ x Δ) u from
      inverseMetricSharpFib_inner (I := I) g₀ x (g0FlatCLM (I := I) g₁ x Δ) u]
    rw [show cotangentToDualLinear (I := I) (x := x) (g0FlatCLM (I := I) g₁ x Δ) u =
        cotangentToDual (I := I) (x := x) (g0FlatCLM (I := I) g₁ x Δ) u from rfl]
    rw [cotangentToDual_g0FlatCLM (I := I) g₁ x Δ u]
  have hRHS : Tensor0SSpace.eval
      ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        cometricRaiseSlot0Fib (I := I) g₀ 1 x D) om) YZ =
      Tensor0SSpace.toModel D
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x u)
          (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ k))) := by
    rw [cometricRaiseSlot0Fib_clm_apply (I := I) g₀ 1 x D om]
    rw [← Tensor0SSpace.toModel_apply_tangent]
    rw [Tensor0SBundle.toModel_interiorProduct_apply (I := I) (M := M) (1 + 1) x
      (inverseMetricSharpFib (I := I) g₀ x om) D
        (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ k)), ← hu]
  rw [hLHS, hRHS]
  have hum : unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ T) x =
      Tensor0SSpace.toModel D := rfl
  have hunitModelEval (W : SmoothCcTensor g₀ 0 3) (a b c : TangentSpace I x) :
      unitModel (I := I) (M := M) g₀ 3 W x
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x a,
            tangentSpaceModelContinuousLinearEquiv (I := I) x b,
            tangentSpaceModelContinuousLinearEquiv (I := I) x c] =
        Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3 W x) ![a, b, c] := by
    rw [unitModel, unitEvalSection_apply]
    rw [show unitTensor (I := I) (M := M) x =
      unitZeroSec (I := I) (M := M) x from rfl]
    rw [show ![tangentSpaceModelContinuousLinearEquiv (I := I) x a,
          tangentSpaceModelContinuousLinearEquiv (I := I) x b,
          tangentSpaceModelContinuousLinearEquiv (I := I) x c] =
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![a, b, c] i)) from by
      funext i
      fin_cases i <;> rfl]
    rw [Tensor0SSpace.toModel_apply_tangent]
  rw [show Tensor0SSpace.toModel D
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x u)
          (fun k => tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ k))) =
      unitModel (I := I) (M := M) g₀ 3 (koszulCovecCc (I := I) g₀ T) x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x u,
          tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ 0),
          tangentSpaceModelContinuousLinearEquiv (I := I) x (YZ 1)] from by
    rw [hum]
    congr 1
    funext k
    fin_cases k <;> rfl]
  rw [koszulCovecCc_unitModel (I := I) g₀ T x (YZ 0) (YZ 1) u]
  rw [connectionDifferenceInner_g1_eq_half_covGrad_ccTensor02Symm (I := I) g₀ g₁ T htie x (YZ 0) (YZ 1) u]
  rw [ccTensor02SymmCovGrad3]
  rw [hunitModelEval, hunitModelEval, hunitModelEval]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_domDomCongrSection_eq (g₀ : SmoothRiemannianMetric I M) {s : ℕ}
    (σ : Equiv.Perm (Fin s)) (S : SmoothCcTensor g₀ 0 s) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 0 s x
        ((domDomCongrSection (I := I) g₀ σ S).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 s x (S.toSection x) := by
  have h := riemannianFiberNormSq_iteratedCovGrad_domDomCongrSection (I := I) (M := M) g₀ σ S 0 x
  simpa using h

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma exists_iteratedCovGrad_cometricRaiseSlot0Field_eq (g₀ : SmoothRiemannianMetric I M)
    (s : ℕ) (W : SmoothCcTensor g₀ 0 (s + 2)) (i : ℕ) :
    ∃ σ : Equiv.Perm (Fin ((s + i) + 2)),
      iteratedCovGrad (I := I) g₀ 1 (s + 1) i
          (cometricRaiseSlot0Field (I := I) (M := M) g₀ s W) =
        castCcTensorRank g₀ 1 (by omega : (s + i) + 1 = (s + 1) + i)
          (cometricRaiseSlot0Field (I := I) (M := M) g₀ (s + i)
            (domDomCongrSection (I := I) g₀ σ
              (castCcTensorRank g₀ 0 (by omega : (s + 2) + i = (s + i) + 2)
                (iteratedCovGrad (I := I) g₀ 0 (s + 2) i W)))) := by
  induction i with
  | zero =>
      refine ⟨Equiv.refl _, ?_⟩
      rw [iteratedCovGrad_zero, iteratedCovGrad_zero]
      rw [show (castCcTensorRank g₀ 0 (by omega : (s + 2) + 0 = (s + 0) + 2) W) = W from rfl]
      rw [domDomCongrSection_refl (I := I) (M := M) g₀ W]
      rfl
  | succ i ih =>
      obtain ⟨σ, hσ⟩ := ih
      let σ' := Equiv.Perm.decomposeFin.symm (0, σ)
      refine ⟨σ'.trans (Equiv.swap (0 : Fin ((s + i) + 2 + 1)) 1), ?_⟩
      rw [iteratedCovGrad_succ, hσ]
      rw [covGrad_castCcTensorRank (I := I) (M := M) g₀ 1
        (by omega : (s + i) + 1 = (s + 1) + i)]
      rw [covGrad_cometricRaiseSlot0Field_eq (I := I) (M := M) g₀ (s + i)]
      rw [covGrad_domDomCongrSection]
      rw [domDomCongrSection_comp (I := I) (M := M) g₀ σ'
        (Equiv.swap (0 : Fin ((s + i) + 2 + 1)) 1)]
      rw [covGrad_castCcTensorRank (I := I) (M := M) g₀ 0
        (by omega : (s + 2) + i = (s + i) + 2)]
      rw [← iteratedCovGrad_succ]
      rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq
    (g₀ : SmoothRiemannianMetric I M) (s : ℕ) (W : SmoothCcTensor g₀ 0 (s + 2)) (i : ℕ) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 1 ((s + 1) + i) x
        ((iteratedCovGrad (I := I) g₀ 1 (s + 1) i
          (cometricRaiseSlot0Field (I := I) (M := M) g₀ s W)).toSection x) =
      riemannianFiberNormSq (I := I) (M := M) g₀ 0 ((s + 2) + i) x
        ((iteratedCovGrad (I := I) g₀ 0 (s + 2) i W).toSection x) := by
  obtain ⟨σ, hσ⟩ := exists_iteratedCovGrad_cometricRaiseSlot0Field_eq g₀ s W i
  rw [hσ, riemannianFiberNormSq_castCcTensorRank_eq, riemannianFiberNormSq_cometricRaiseSlot0Field_eq,
    riemannianFiberNormSq_domDomCongrSection_eq, riemannianFiberNormSq_castCcTensorRank_eq]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
/-- Raising a Koszul covector is isometric at every order. The full contraction
therefore needs only the next derivative of the metric perturbation. -/
theorem riemannianFiberNormSq_iteratedCovGrad_raisedKoszul_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm g₀ T y v w)
    (i : ℕ) (x : M) :
    riemannianFiberNormSq g₀ 1 (2 + i) x ((iteratedCovGrad g₀ 1 2 i (raisedKoszul g₀ g₁)).toSection x) ≤
      riemannianFiberNormSq g₀ 0 (2 + (i + 1)) x ((iteratedCovGrad g₀ 0 2 (i + 1) T).toSection x) := by
  rw [raisedKoszul_eq_cometricRaiseSlot0Field_koszulCovecCc g₀ g₁ T htie,
    riemannianFiberNormSq_iteratedCovGrad_cometricRaiseSlot0Field_eq g₀ 1 (koszulCovecCc g₀ T) i x]
  exact riemannianFiberNormSq_iteratedCovGrad_koszulCovecCc_le_succ g₀ T i x

omit [NeZero (Module.finrank ℝ E)] in
theorem norm_iteratedCovGrad_raisedKoszul_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm g₀ T y v w)
    (i : ℕ) :
    ‖iteratedCovGrad g₀ 1 2 i (raisedKoszul g₀ g₁)‖ ≤ ‖iteratedCovGrad g₀ 0 2 (i + 1) T‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [one_mul] using norm_sq_le_of_riemannianFiberNormSq_le g₀
    (iteratedCovGrad g₀ 1 2 i (raisedKoszul g₀ g₁)) (iteratedCovGrad g₀ 0 2 (i + 1) T) (K := 1)
    (fun x => by
      rw [one_mul]
      exact riemannianFiberNormSq_iteratedCovGrad_raisedKoszul_le g₀ g₁ T htie i x)

omit [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_iteratedCovGrad_raisedKoszul_perComponent_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ T y v w)
    (i : ℕ) (x : M)
    {n : ℕ} (e : Fin n → TangentSpace I x) (hn : n = Module.finrank ℝ E)
    (horth : ∀ a b : Fin n, g₀.inner x (e a) (e b) = if a = b then (1 : ℝ) else 0)
    (K : Fin 1 → Fin n) (J : Fin (2 + i) → Fin n) :
    (fiberNormSqComponent (I := I) (M := M) g₀ x 1 (2 + i)
        ((iteratedCovGrad (I := I) g₀ 1 2 i (raisedKoszul (I := I) g₀ g₁)).toSection x)
        n e K J) ^ 2 ≤
      riemannianFiberNormSq g₀ 0 (2 + (i + 1)) x ((iteratedCovGrad g₀ 0 2 (i + 1) T).toSection x) :=
  (fiberNormSqComponent_sq_le_riemannianFiberNormSq g₀ 1 (2 + i) x _ e hn horth K J).trans
    (riemannianFiberNormSq_iteratedCovGrad_raisedKoszul_le g₀ g₁ T htie i x)

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
