/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Matrix.Perturbation
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Matrix.NullVector
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Uhlenbeck.TestJets
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricPullback
import ReasLib.Geometry.DifferentialGeometry.Analysis.Calculus.MultilinearPullback
import ReasLib.Geometry.DifferentialGeometry.Analysis.Calculus.Multilinear
import ReasLib.Geometry.DifferentialGeometry.Analysis.Calculus.FiniteDimension
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.TriangularJets
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.Laplacian.PullbackTensor
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.Laplacian.CovariantTensor
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.TensorNabla.TotalPullback

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open HamiltonHarnack

open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped _root_.Manifold ContDiff BigOperators _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

private theorem tensor0S_hasDerivAt_of_pullback_of_endomorphism
    {k : ℕ} {x : M} {t : ℝ} (A : ℝ → Tensor0SSpace k I x)
    (B : Tensor0SSpace k I x) (L : TangentSpace I x →L[ℝ] TangentSpace I x)
    (φ : ℝ → TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hφ : ∀ v, HasDerivAt (fun s => φ s v) (L (φ t v)) t)
    (hA : ∀ v : Fin k → TangentSpace I x, HasDerivAt (fun s => A s (fun q => φ s (v q)))
      (B (fun q => φ t (v q))) t) :
    ∀ v, HasDerivAt (fun s => A s v)
      ((B - covariantEndomorphismAction0S (A t) L) v) t := by
  let : NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin k => TangentSpace I x) ℝ) :=
    ContinuousMultilinearMap.normedAddCommGroup
  let : NormedSpace ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin k => TangentSpace I x) ℝ) :=
    ContinuousMultilinearMap.normedSpace
  let : TopologicalSpace (ContinuousMultilinearMap ℝ (fun _ : Fin k => TangentSpace I x) ℝ) :=
    ContinuousMultilinearMap.instTopologicalSpace
  let e := tensor0SSpaceFiberContinuousLinearEquiv (I := I) k x
  have hφd : DifferentiableAt ℝ (fun s => (φ s).toContinuousLinearMap) t :=
    differentiableAt_clm_apply.mpr (fun v => (hφ v).differentiableAt)
  have hT : HasDerivAt (fun s => (e (A s)).compContinuousLinearMap
      (fun _ => (φ s).toContinuousLinearMap))
      ((e B).compContinuousLinearMap (fun _ => (φ t).toContinuousLinearMap)) t := by
    apply ContinuousMultilinearMap.hasDerivAt_of_basis_eval (coordinateFrameAtToBasis (I := I) x)
    intro m
    exact hA (fun q => coordinateFrameAtToBasis (I := I) x (m q))
  have hAd := ContinuousMultilinearMap.differentiableAt_of_compContinuousLinearMap
    (f := fun s => e (A s)) (A := fun s => (φ s).toContinuousLinearMap)
    (φ t) rfl hφd hT.differentiableAt
  have hEq (v : Fin k → TangentSpace I x) :=
    (hAd.hasDerivAt.continuousMultilinearMap_apply (fun q => hφ (v q))).unique (hA v)
  have hder : deriv (fun s => e (A s)) t = e (B - covariantEndomorphismAction0S (A t) L) := by
    ext v
    have h := hEq (fun q => (φ t).symm (v q))
    simp only [ContinuousLinearEquiv.apply_symm_apply] at h
    change (deriv (fun s => e (A s)) t) v = _
    change (deriv (fun s => e (A s)) t) v =
      (B - covariantEndomorphismAction0S (A t) L) v
    rw [Tensor0SSpace.sub_apply, covariantEndomorphismAction0S_apply]
    exact eq_sub_of_add_eq h
  intro v
  have hd := (hAd.hasDerivAt.congr_deriv hder).continuousMultilinearMap_apply
    (fun q => hasDerivAt_const t (v q))
  have hz : (∑ i, (e (A t)) (Function.update v i 0)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact (e (A t)).map_coord_zero i (Function.update_self i 0 v)
  rw [hz, add_zero] at hd
  convert hd using 1 <;> rfl


private theorem tensor0S_hasDerivAt_laplacian_of_pullback
    [I.Boundaryless] [T2Space M] {k : ℕ} {t : ℝ}
    (g : SmoothRiemannianMetric I M)
    (A : ℝ → Tensor0SField (I := I) (M := M) (n := ∞) k)
    (B : ∀ y, Tensor0SSpace k I y)
    (φ : ℝ → ∀ y, TangentSpace I y ≃L[ℝ] TangentSpace I y)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun y => (⟨y, (φ t y).toContinuousLinearMap⟩ :
        TotalSpace (E →L[ℝ] E) (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y))))
    (x : M) (L : TangentSpace I x →L[ℝ] TangentSpace I x)
    (hode : ∀ v, HasDerivAt (fun s => φ s x v) (L (φ t x v)) t)
    (hA : ∀ v, HasDerivAt
      (fun s => tensor0SPullbackCLE k (φ s x).toLinearEquiv (A s x) v)
      (rawBundleConnLap g
        ((CovariantDerivative.pullbackFiberwiseLinearEquiv
          (fun y => (φ t y).toLinearEquiv) hφ.clm_bundle_map (LeviCivita g)).multilinear k)
        (fun y => tensor0SPullbackCLE k (φ t y).toLinearEquiv (A t y)) x v +
        tensor0SPullbackCLE k (φ t x).toLinearEquiv (B x) v) t) :
    ∀ v, HasDerivAt (fun s => A s x v)
      ((roughLap0SField g (A t) x + B x - covariantEndomorphismAction0S (A t x) L) v) t := by
  apply tensor0S_hasDerivAt_of_pullback_of_endomorphism
    (fun s => A s x) (roughLap0SField g (A t) x + B x) L (fun s => φ s x) hode
  intro v
  have hlap := rawBundleConnLap_multilinear_pullbackFiberwiseLinearEquiv
    (φ t) hφ g (LeviCivita g) k ((A t).contMDiff x |>.of_le
      (show (2 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top))
  have hbase := rawBundleConnLap_multilinear_eq_roughLap0SField g (A t) x
  rw [hbase] at hlap
  have hlap' : rawBundleConnLap g
      ((CovariantDerivative.pullbackFiberwiseLinearEquiv
        (fun y => (φ t y).toLinearEquiv) hφ.clm_bundle_map (LeviCivita g)).multilinear k)
      (fun y => tensor0SPullbackCLE k (φ t y).toLinearEquiv (A t y)) x =
      tensor0SPullbackCLE k (φ t x).toLinearEquiv (roughLap0SField g (A t) x) := hlap
  have h := hA v
  rw [hlap'] at h
  simp only [tensor0SPullbackCLE_apply, tensor0SPullbackCLM_apply] at h
  convert h using 1
  · rfl

open DifferentialGeometry.Geometry.Curvature

private theorem hamilton_test_jets_of_pullback
    [I.Boundaryless] [T2Space M] {t : ℝ}
    (gSource : RiemannianMetric (TangentSpace I : M → Type _))
    (g : SmoothRiemannianMetric I M) (x : M) (τ : ℝ)
    (Ric : Tensor0SSpace 2 I x)
    (U : ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (W : ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 1)
    (φ : ℝ → ∀ y, TangentSpace I y ≃L[ℝ] TangentSpace I y)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun y => (⟨y, (φ t y).toContinuousLinearMap⟩ :
        TotalSpace (E →L[ℝ] E) (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y))))
    (hiso : ∀ X Y, g.inner x (φ t x X) (φ t x Y) = gSource.inner x X Y)
    (hode : ∀ v, HasDerivAt (fun s => φ s x v)
      ((ricciEndAt g Ric).toContinuousLinearMap (φ t x v)) t)
    (hDW : ∀ X Y,
      (CovariantDerivative.pullbackFiberwiseLinearEquiv
        (fun y => (φ t y).toLinearEquiv) hφ.clm_bundle_map (LeviCivita g)).multilinear 1
        (fun y => tensor0SPullbackCLE 1 (φ t y).toLinearEquiv (W t y))
        x (φ t x X) (fun _ => Y) = 0)
    (hDU : ∀ X Y Z,
      (CovariantDerivative.pullbackFiberwiseLinearEquiv
        (fun y => (φ t y).toLinearEquiv) hφ.clm_bundle_map (LeviCivita g)).multilinear 2
        (fun y => tensor0SPullbackCLE 2 (φ t y).toLinearEquiv (U t y))
        x (φ t x X) (vec2 Y Z) =
      (1 / 2 : ℝ) *
        (tensor0SPullbackCLE 2 (φ t x).toLinearEquiv Ric ![X, Y] *
          tensor0SPullbackCLE 1 (φ t x).toLinearEquiv (W t x) (fun _ => Z) -
        tensor0SPullbackCLE 2 (φ t x).toLinearEquiv Ric ![X, Z] *
          tensor0SPullbackCLE 1 (φ t x).toLinearEquiv (W t x) (fun _ => Y)) +
      (1 / (4 * τ) : ℝ) *
        (gSource.inner x X Y *
          tensor0SPullbackCLE 1 (φ t x).toLinearEquiv (W t x) (fun _ => Z) -
        gSource.inner x X Z *
          tensor0SPullbackCLE 1 (φ t x).toLinearEquiv (W t x) (fun _ => Y)))
    (hUt : ∀ v, HasDerivAt
      (fun s => tensor0SPullbackCLE 2 (φ s x).toLinearEquiv (U s x) v)
      (rawBundleConnLap g
        ((CovariantDerivative.pullbackFiberwiseLinearEquiv
          (fun y => (φ t y).toLinearEquiv) hφ.clm_bundle_map (LeviCivita g)).multilinear 2)
        (fun y => tensor0SPullbackCLE 2 (φ t y).toLinearEquiv (U t y)) x v) t)
    (hWt : ∀ v, HasDerivAt
      (fun s => tensor0SPullbackCLE 1 (φ s x).toLinearEquiv (W s x) v)
      (rawBundleConnLap g
        ((CovariantDerivative.pullbackFiberwiseLinearEquiv
          (fun y => (φ t y).toLinearEquiv) hφ.clm_bundle_map (LeviCivita g)).multilinear 1)
        (fun y => tensor0SPullbackCLE 1 (φ t y).toLinearEquiv (W t y)) x v +
      (1 / τ : ℝ) * tensor0SPullbackCLE 1 (φ t x).toLinearEquiv (W t x) v) t) :
    totalNabla0SFun 1 (LeviCivita g) (W t) x = 0 ∧
    (∀ X Y Z, totalNabla0SFun 2 (LeviCivita g) (U t) x ![X, Y, Z] =
      (1 / 2 : ℝ) * (Ric ![X, Y] * W t x (fun _ => Z) - Ric ![X, Z] * W t x (fun _ => Y)) +
      (1 / (4 * τ) : ℝ) * (g.inner x X Y * W t x (fun _ => Z) -
        g.inner x X Z * W t x (fun _ => Y))) ∧
    (∀ v, HasDerivAt (fun s => U s x v)
      ((roughLap0SField g (U t) x -
        covariantEndomorphismAction0S (U t x) (ricciEndAt g Ric).toContinuousLinearMap) v) t) ∧
    (∀ v, HasDerivAt (fun s => W s x v)
      ((roughLap0SField g (W t) x + (1 / τ : ℝ) • W t x -
        covariantEndomorphismAction0S (W t x) (ricciEndAt g Ric).toContinuousLinearMap) v) t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply tensor0SSpace_ext
    intro v
    have h := hDW ((φ t x).symm (v 0)) ((φ t x).symm (v 1))
    rw [multilinear_pullback_eq_totalNabla0SFun (φ t) hφ] at h
    simp only [tensor0SPullbackCLE_apply, tensor0SPullbackCLM_apply] at h
    have hv : (fun q => (φ t x).toLinearEquiv
        ((Fin.cons ((φ t x).symm (v 0)) (fun _ : Fin 1 => (φ t x).symm (v 1)) : Fin 2 → TangentSpace I x) q)) = v := by
      funext q
      fin_cases q <;> simp
    rw [hv] at h
    exact h
  · intro X Y Z
    have h := hDU ((φ t x).symm X) ((φ t x).symm Y) ((φ t x).symm Z)
    rw [multilinear_pullback_eq_totalNabla0SFun (φ t) hφ] at h
    simp only [tensor0SPullbackCLE_apply, tensor0SPullbackCLM_apply] at h
    have hv2 (A B : TangentSpace I x) :
        (fun q => (φ t x).toLinearEquiv (![(φ t x).symm A, (φ t x).symm B] q)) = ![A, B] := by
      funext q
      fin_cases q <;> simp
    have hv3 : (fun q => (φ t x).toLinearEquiv
        ((Fin.cons ((φ t x).symm X) (vec2 ((φ t x).symm Y) ((φ t x).symm Z)) : Fin 3 → TangentSpace I x) q)) =
        ![X, Y, Z] := by
      funext q
      fin_cases q <;> exact (φ t x).apply_symm_apply _
    have hv1 (A : TangentSpace I x) :
        (fun _ : Fin 1 => (φ t x).toLinearEquiv ((φ t x).symm A)) = (fun _ => A) := by
      funext q
      exact (φ t x).apply_symm_apply A
    rw [hv3] at h
    simpa only [hv2, hv1, ← hiso, ContinuousLinearEquiv.apply_symm_apply] using h
  · intro v
    have h := tensor0S_hasDerivAt_laplacian_of_pullback g U (fun _ => 0) φ hφ x
      (ricciEndAt g Ric).toContinuousLinearMap hode
      (fun w => by simpa only [map_zero, Tensor0SSpace.zero_apply, add_zero] using hUt w) v
    simpa only [add_zero] using h
  · exact tensor0S_hasDerivAt_laplacian_of_pullback g W (fun y => (1 / τ : ℝ) • W t y)
      φ hφ x (ricciEndAt g Ric).toContinuousLinearMap hode
      (fun v => by simpa only [map_smul, Tensor0SSpace.smul_apply, smul_eq_mul] using hWt v)



namespace HamiltonHarnack

/-- Isometric invariance of the full tensor contraction, with no assumptions
on the symmetry of either test tensor. -/
theorem tensorQuadratic_pullback {x y : M}
    (gSource gTarget : SmoothRiemannianMetric I M)
    (e : TangentSpace I x ≃ₗ[ℝ] TangentSpace I y)
    (hiso : ∀ u v, gTarget.inner y (e u) (e v) = gSource.inner x u v)
    (K : Tensor0SSpace 4 I y) (P : Tensor0SSpace 3 I y) (B : Tensor0SSpace 2 I y)
    (U : Tensor0SSpace 2 I y) (W : Tensor0SSpace 1 I y) :
    tensorQuadratic gSource (tensor0SPullbackCLE 4 e K) (tensor0SPullbackCLE 3 e P)
      (tensor0SPullbackCLE 2 e B) (tensor0SPullbackCLE 2 e U) (tensor0SPullbackCLE 1 e W) =
    tensorQuadratic gTarget K P B U W := by
  unfold tensorQuadratic
  rw [← tensor0SPullbackCLE_product, ← tensor0SPullbackCLE_product,
    ← tensor0SPullbackCLE_product, inner0S_tensor0SPullbackCLE gSource gTarget x y 4 e hiso,
    inner0S_tensor0SPullbackCLE gSource gTarget x y 3 e hiso,
    inner0S_tensor0SPullbackCLE gSource gTarget x y 2 e hiso]

variable [T2Space M] {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
variable (clock : HarnackClock) (gSource : SmoothRiemannianMetric I M)
variable (φ : ℝ → ∀ y : M, TangentSpace I y ≃L[ℝ] TangentSpace I y)
variable (U : ℝ → Tensor0SField (I := I) (M := M) ∞ 2)
variable (W : ℝ → Tensor0SField (I := I) (M := M) ∞ 1)

/-- Hamilton's quadratic form expressed in the reference metric. -/
def pulledTestQuadratic (r : ℝ) (y : M) : ℝ :=
  let e := (φ r y).toLinearEquiv
  let g := S.base.metric r
  tensorQuadratic gSource (tensor0SPullbackCLE 4 e (hamiltonKField S r y))
    (tensor0SPullbackCLE 3 e (hamiltonPField g y))
    (tensor0SPullbackCLE 2 e (hamiltonMOriginField clock.origin r g y))
    (tensor0SPullbackCLE 2 e (U r y)) (tensor0SPullbackCLE 1 e (W r y))

def pulledPerturbedTestQuadratic (phi : ℝ → M → ℝ) (psi : ℝ → ℝ) (r : ℝ) (y : M) : ℝ :=
  let e := (φ r y).toLinearEquiv
  pulledTestQuadratic S clock gSource φ U W r y +
    (phi r y / (r - clock.origin)) * normSq0S gSource y 1 (tensor0SPullbackCLE 1 e (W r y)) +
    psi r * normSq0S gSource y 2 (tensor0SPullbackCLE 2 e (U r y))

theorem pulledTestQuadratic_eq (r : ℝ) (y : M)
    (hiso : ∀ u v, (S.base.metric r).inner y (φ r y u) (φ r y v) = gSource.inner y u v) :
    pulledTestQuadratic S clock gSource φ U W r y = testQuadratic S clock U W r y :=
  tensorQuadratic_pullback gSource (S.base.metric r) (φ r y).toLinearEquiv hiso _ _ _ _ _

theorem pulledPerturbedTestQuadratic_eq (phi : ℝ → M → ℝ) (psi : ℝ → ℝ)
    (r : ℝ) (y : M)
    (hiso : ∀ u v, (S.base.metric r).inner y (φ r y u) (φ r y v) = gSource.inner y u v) :
    pulledPerturbedTestQuadratic S clock gSource φ U W phi psi r y =
      perturbedTestQuadratic S clock U W phi psi r y := by
  dsimp only [pulledPerturbedTestQuadratic, perturbedTestQuadratic, normSq0S]
  rw [pulledTestQuadratic_eq S clock gSource φ U W r y hiso,
    inner0S_tensor0SPullbackCLE gSource (S.base.metric r) y y 1 (φ r y).toLinearEquiv hiso,
    inner0S_tensor0SPullbackCLE gSource (S.base.metric r) y y 2 (φ r y).toLinearEquiv hiso]

end HamiltonHarnack

theorem hamilton_harnack_block_evolution_pullback
    [I.Boundaryless] [T2Space M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (clock : HarnackClock) (ht : clock.time ∈ D.regular)
    (gSource : SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : J ∈ nhds clock.time)
    (x : M) {n : ℕ}
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (horth : ∀ i j, gSource.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (U : ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (W : ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 1)
    (hskew : ∀ X Y : TangentSpace I x,
      U clock.time x ![X, Y] = -U clock.time x ![Y, X])
    (φ : ℝ → ∀ y, TangentSpace I y ≃L[ℝ] TangentSpace I y)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun y => (⟨y, (φ clock.time y).toContinuousLinearMap⟩ :
        TotalSpace (E →L[ℝ] E) (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y))))
    (hiso : ∀ r ∈ J, ∀ y X Y, (S.family.metric r).inner y (φ r y X) (φ r y Y) = gSource.inner y X Y)
    (hode : ∀ v, HasDerivAt (fun s => φ s x v)
      ((ricciEndAt (S.family.metric clock.time) (metricRicci (S.family.metric clock.time) x)).toContinuousLinearMap (φ clock.time x v)) clock.time)
    (hDW : ∀ X Y,
      (CovariantDerivative.pullbackFiberwiseLinearEquiv
        (fun y => (φ clock.time y).toLinearEquiv) hφ.clm_bundle_map (LeviCivita (S.family.metric clock.time))).multilinear 1
        (fun y => tensor0SPullbackCLE 1 (φ clock.time y).toLinearEquiv (W clock.time y))
        x (φ clock.time x X) (fun _ => Y) = 0)
    (hDU : ∀ X Y Z,
      (CovariantDerivative.pullbackFiberwiseLinearEquiv
        (fun y => (φ clock.time y).toLinearEquiv) hφ.clm_bundle_map (LeviCivita (S.family.metric clock.time))).multilinear 2
        (fun y => tensor0SPullbackCLE 2 (φ clock.time y).toLinearEquiv (U clock.time y))
        x (φ clock.time x X) (vec2 Y Z) =
      (1 / 2 : ℝ) *
        (tensor0SPullbackCLE 2 (φ clock.time x).toLinearEquiv (metricRicci (S.family.metric clock.time) x) ![X, Y] *
          tensor0SPullbackCLE 1 (φ clock.time x).toLinearEquiv (W clock.time x) (fun _ => Z) -
        tensor0SPullbackCLE 2 (φ clock.time x).toLinearEquiv (metricRicci (S.family.metric clock.time) x) ![X, Z] *
          tensor0SPullbackCLE 1 (φ clock.time x).toLinearEquiv (W clock.time x) (fun _ => Y)) +
      (1 / (4 * clock.elapsed) : ℝ) *
        (gSource.inner x X Y *
          tensor0SPullbackCLE 1 (φ clock.time x).toLinearEquiv (W clock.time x) (fun _ => Z) -
        gSource.inner x X Z *
          tensor0SPullbackCLE 1 (φ clock.time x).toLinearEquiv (W clock.time x) (fun _ => Y)))
    (hUt : ∀ v, HasDerivAt
      (fun s => tensor0SPullbackCLE 2 (φ s x).toLinearEquiv (U s x) v)
      (rawBundleConnLap (S.family.metric clock.time)
        ((CovariantDerivative.pullbackFiberwiseLinearEquiv
          (fun y => (φ clock.time y).toLinearEquiv) hφ.clm_bundle_map (LeviCivita (S.family.metric clock.time))).multilinear 2)
        (fun y => tensor0SPullbackCLE 2 (φ clock.time y).toLinearEquiv (U clock.time y)) x v) clock.time)
    (hWt : ∀ v, HasDerivAt
      (fun s => tensor0SPullbackCLE 1 (φ s x).toLinearEquiv (W s x) v)
      (rawBundleConnLap (S.family.metric clock.time)
        ((CovariantDerivative.pullbackFiberwiseLinearEquiv
          (fun y => (φ clock.time y).toLinearEquiv) hφ.clm_bundle_map (LeviCivita (S.family.metric clock.time))).multilinear 1)
        (fun y => tensor0SPullbackCLE 1 (φ clock.time y).toLinearEquiv (W clock.time y)) x v +
      (1 / clock.elapsed : ℝ) * tensor0SPullbackCLE 1 (φ clock.time x).toLinearEquiv (W clock.time x) v) clock.time) :
    let q := pulledTestQuadratic S clock gSource φ U W
    HasDerivAt (fun r : Real => q r x)
        (deriv (fun r : Real => q r x) clock.time) clock.time ∧
      deriv (fun r : Real => q r x) clock.time -
          laplacianAt (I := I) (flowG (I := I) S) clock.time
            (q clock.time) x =
        let B := basis.map (φ clock.time x).toLinearEquiv
        blockReaction S clock B
          (fun i j => U clock.time x (vec2 (B i) (B j)))
          (fun i => W clock.time x (fun _ : Fin 1 => B i)) := by
  dsimp only
  have htJ : clock.time ∈ J := mem_of_mem_nhds hJ
  obtain ⟨hDW', hDU', hUt', hWt'⟩ := hamilton_test_jets_of_pullback
    gSource.toRiemannianMetric (S.family.metric clock.time) x clock.elapsed
    (metricRicci (S.family.metric clock.time) x) U W φ hφ
    (hiso clock.time htJ x) hode hDW hDU hUt hWt
  let B := basis.map (φ clock.time x).toLinearEquiv
  have hB : ∀ i j, (S.base.metric clock.time).inner x (B i) (B j) = if i = j then 1 else 0 :=
    fun i j => (hiso clock.time htJ x (basis i) (basis j)).trans (horth i j)
  obtain ⟨hqd, hqheat⟩ := hamilton_harnack_block_exact_evolution_of_tensor_test_jet
    S hS clock ht x B hB U W hskew hDW' hDU' hUt' hWt'
  let qOriginal := testQuadratic S clock U W
  let qFixed := pulledTestQuadratic S clock gSource φ U W
  have heq (r : ℝ) (hr : r ∈ J) (y : M) : qFixed r y = qOriginal r y :=
    pulledTestQuadratic_eq S clock gSource φ U W r y (hiso r hr y)
  have hspace : qFixed clock.time = qOriginal clock.time := funext (heq clock.time htJ)
  have htime : (fun r => qFixed r x) =ᶠ[nhds clock.time] (fun r => qOriginal r x) := by
    filter_upwards [hJ] with r hr
    exact heq r hr x
  have hqdFixed := hqd.congr_of_eventuallyEq htime
  refine ⟨hqdFixed.congr_deriv hqdFixed.deriv.symm, ?_⟩
  change deriv (fun r => qFixed r x) clock.time -
    laplacianAt (flowG S) clock.time (qFixed clock.time) x = _
  rw [hqdFixed.deriv, hspace]
  exact hqheat

theorem exists_uhlenbeck_isometry_with_hamilton_block_evolution [I.Boundaryless] [T2Space M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S)
    {J : Set ℝ} {s : ℝ} (hJ : J.OrdConnected) (hs : s ∈ J)
    (hJD : J ⊆ D.regular)
    (gSource : SmoothRiemannianMetric I M)
    (ι₀ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hι₀ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (ι₀ x).toContinuousLinearMap⟩ :
        TotalSpace (E →L[ℝ] E)
          (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))))
    (h₀ : ∀ x v w, (S.family.metric s).inner x (ι₀ x v) (ι₀ x w) =
      gSource.inner x v w) :
    ∃ ι : ℝ → ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x,
      IsUhlenbeckFrame S J s gSource.toRiemannianMetric ι₀ ι ∧
      ∀ (clock : HarnackClock) (_ : clock.time ∈ J) (x : M)
        (U₀ : HamiltonHarnackTwoForm (TangentSpace I x))
        (W₀ : StrongDual ℝ (TangentSpace I x)),
        ∃ (U : ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2)
          (W : ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 1)
          (hι : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
            (fun y => (⟨y, (ι clock.time y).toContinuousLinearMap⟩ :
              TotalSpace (E →L[ℝ] E)
                (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y)))),
          IsFixedTestJet gSource.toRiemannianMetric (S.family.metric clock.time) x clock
            (metricRicci (S.family.metric clock.time) x) U₀ W₀ ι J U W hι ∧
          (J ∈ nhds clock.time → ∀ (n : ℕ)
            (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
            (_ : ∀ i j, gSource.inner x (basis i) (basis j) = if i = j then 1 else 0),
    let q := pulledTestQuadratic S clock gSource ι U W
    HasDerivAt (fun r : Real => q r x)
        (deriv (fun r : Real => q r x) clock.time) clock.time ∧
      deriv (fun r : Real => q r x) clock.time -
          laplacianAt (I := I) (flowG (I := I) S) clock.time
            (q clock.time) x =
        let B := basis.map (ι clock.time x).toLinearEquiv
        blockReaction S clock B
          (fun i j => U clock.time x (vec2 (B i) (B j)))
          (fun i => W clock.time x (fun _ : Fin 1 => B i))) := by
  obtain ⟨ι, hf, hjets⟩ :=
    exists_uhlenbeck_isometry_with_hamilton_test_jets S hS hJ hs hJD
      gSource.toRiemannianMetric ι₀ hι₀ h₀
  refine ⟨ι, hf, ?_⟩
  intro clock ht x U₀ W₀
  obtain ⟨U, W, hι, jet⟩ := hjets clock ht x U₀ W₀
  refine ⟨U, W, hι, jet, ?_⟩
  have horigSkew := jet.skew
  obtain ⟨_, _, _, _, hW, hDW, hDU, hUt, hWt, _⟩ := jet
  intro hnhds n basis horth
  have hRicODE := fun v => (hf.hasDerivWithinAt ht x v).hasDerivAt hnhds
  apply hamilton_harnack_block_evolution_pullback S hS clock (hJD ht) gSource hnhds
    x basis horth U W horigSkew ι hι hf.isometry hRicODE hDW
  · intro X Y Z
    simp only [hW]
    convert hDU X Y Z using 1
    rfl
  · intro v
    exact (hUt v).hasDerivAt hnhds
  · intro v
    exact (hWt v).hasDerivAt hnhds

theorem exists_uhlenbeck_isometry_with_hamilton_block_heat_nonneg [I.Boundaryless] [T2Space M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S)
    {J : Set ℝ} {s : ℝ} (hJ : J.OrdConnected) (hs : s ∈ J)
    (hJD : J ⊆ D.regular)
    (gSource : SmoothRiemannianMetric I M)
    (ι₀ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hι₀ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (ι₀ x).toContinuousLinearMap⟩ :
        TotalSpace (E →L[ℝ] E)
          (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))))
    (h₀ : ∀ x v w, (S.family.metric s).inner x (ι₀ x v) (ι₀ x w) =
      gSource.inner x v w) :
    ∃ ι : ℝ → ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x,
      IsUhlenbeckFrame S J s gSource.toRiemannianMetric ι₀ ι ∧
      ∀ (clock : HarnackClock) (_ : clock.time ∈ J) (x : M)
        (U₀ : HamiltonHarnackTwoForm (TangentSpace I x))
        (W₀ : StrongDual ℝ (TangentSpace I x)),
        ∃ (U : ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2)
          (W : ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 1)
          (hι : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
            (fun y => (⟨y, (ι clock.time y).toContinuousLinearMap⟩ :
              TotalSpace (E →L[ℝ] E)
                (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y)))),
          IsFixedTestJet gSource.toRiemannianMetric (S.family.metric clock.time) x clock
            (metricRicci (S.family.metric clock.time) x) U₀ W₀ ι J U W hι ∧
          (J ∈ nhds clock.time → ∀
            (_ : ∀ (U : HamiltonHarnackTwoForm (TangentSpace I x))
              (W : Tensor0SSpace 1 I x),
              0 ≤ hamiltonHarnackQuadraticAt (I := I) S clock x U W),
              let q := pulledTestQuadratic S clock gSource ι U W
              HasDerivAt (fun r : Real => q r x)
                  (deriv (fun r : Real => q r x) clock.time) clock.time ∧
                0 ≤ deriv (fun r : Real => q r x) clock.time -
                  laplacianAt (I := I) (flowG (I := I) S) clock.time (q clock.time) x) := by
  obtain ⟨ι, hf, hjets⟩ :=
    exists_uhlenbeck_isometry_with_hamilton_block_evolution
      S hS hJ hs hJD gSource ι₀ hι₀ h₀
  refine ⟨ι, hf, ?_⟩
  intro clock ht x U₀ W₀
  obtain ⟨U, W, hι, jet, hevo⟩ := hjets clock ht x U₀ W₀
  refine ⟨U, W, hι, jet, ?_⟩
  intro hnhds hnonneg
  classical
  obtain ⟨basis, horth⟩ :=
    DifferentialGeometry.Tensor0SBundle.exists_orthonormal_basis (I := I) gSource x
  let n := Module.finrank ℝ (TangentSpace I x)
  obtain ⟨hqd, hqheat⟩ := hevo hnhds n basis horth
  refine ⟨hqd, ?_⟩
  rw [hqheat]
  let B := basis.map (ι clock.time x).toLinearEquiv
  have hB : ∀ i j, (S.base.metric clock.time).inner x (B i) (B j) =
      if i = j then 1 else 0 :=
    fun i j => (hf.isometry clock.time ht x (basis i) (basis j)).trans (horth i j)
  have hM := hamiltonMOriginField_eq_hamiltonMAt S hS clock (hJD ht) x
  have hUc (a b : Fin n) :
      U clock.time x (vec2 (B a) (B b)) = -U clock.time x (vec2 (B b) (B a)) := by
    have hv (a b : Fin n) : vec2 (B a) (B b) = ![B a, B b] := by
      funext q
      fin_cases q <;> rfl
    simpa only [hv] using jet.skew (B a) (B b)
  have hreaction := hamiltonBlockJ_add_sigmaSquare_nonneg_of_harnack_nonneg S clock (hJD ht) x
    B hB hnonneg (fun a b => U clock.time x (vec2 (B a) (B b)))
      (fun a => W clock.time x (fun _ : Fin 1 => B a)) hUc
  have hv2 (X Y : TangentSpace I x) : vec2 X Y = ![X, Y] := by
    funext q
    fin_cases q <;> rfl
  have hv3 (X Y Z : TangentSpace I x) : vec3 X Y Z = ![X, Y, Z] := by
    funext q
    fin_cases q <;> rfl
  simpa only [blockReaction, hM, hamiltonPField_apply, tensor04StandardAt_apply, B,
    hv2, hv3] using hreaction


theorem hamilton_perturbed_harnack_block_evolution_within_pullback
    [I.Boundaryless] [T2Space M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (clock : HarnackClock) (ht : clock.time ∈ D.regular)
    (gSource : SmoothRiemannianMetric I M)
    {J : Set ℝ} (hJ : J ∈ nhds clock.time)
    (x : M) {T : Set Real} (hT : UniqueDiffWithinAt Real T clock.time) {n : ℕ}
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (horth : ∀ i j, gSource.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (U : ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (W : ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 1)
    (hskew : ∀ X Y : TangentSpace I x,
      U clock.time x ![X, Y] = -U clock.time x ![Y, X])
    (φ : ℝ → ∀ y, TangentSpace I y ≃L[ℝ] TangentSpace I y)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun y => (⟨y, (φ clock.time y).toContinuousLinearMap⟩ :
        TotalSpace (E →L[ℝ] E) (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y))))
    (hiso : ∀ r ∈ J, ∀ y X Y, (S.family.metric r).inner y (φ r y X) (φ r y Y) = gSource.inner y X Y)
    (hode : ∀ v, HasDerivAt (fun s => φ s x v)
      ((ricciEndAt (S.family.metric clock.time) (metricRicci (S.family.metric clock.time) x)).toContinuousLinearMap (φ clock.time x v)) clock.time)
    (hDW : ∀ X Y,
      (CovariantDerivative.pullbackFiberwiseLinearEquiv
        (fun y => (φ clock.time y).toLinearEquiv) hφ.clm_bundle_map (LeviCivita (S.family.metric clock.time))).multilinear 1
        (fun y => tensor0SPullbackCLE 1 (φ clock.time y).toLinearEquiv (W clock.time y))
        x (φ clock.time x X) (fun _ => Y) = 0)
    (hDU : ∀ X Y Z,
      (CovariantDerivative.pullbackFiberwiseLinearEquiv
        (fun y => (φ clock.time y).toLinearEquiv) hφ.clm_bundle_map (LeviCivita (S.family.metric clock.time))).multilinear 2
        (fun y => tensor0SPullbackCLE 2 (φ clock.time y).toLinearEquiv (U clock.time y))
        x (φ clock.time x X) (vec2 Y Z) =
      (1 / 2 : ℝ) *
        (tensor0SPullbackCLE 2 (φ clock.time x).toLinearEquiv (metricRicci (S.family.metric clock.time) x) ![X, Y] *
          tensor0SPullbackCLE 1 (φ clock.time x).toLinearEquiv (W clock.time x) (fun _ => Z) -
        tensor0SPullbackCLE 2 (φ clock.time x).toLinearEquiv (metricRicci (S.family.metric clock.time) x) ![X, Z] *
          tensor0SPullbackCLE 1 (φ clock.time x).toLinearEquiv (W clock.time x) (fun _ => Y)) +
      (1 / (4 * clock.elapsed) : ℝ) *
        (gSource.inner x X Y *
          tensor0SPullbackCLE 1 (φ clock.time x).toLinearEquiv (W clock.time x) (fun _ => Z) -
        gSource.inner x X Z *
          tensor0SPullbackCLE 1 (φ clock.time x).toLinearEquiv (W clock.time x) (fun _ => Y)))
    (hUt : ∀ v, HasDerivAt
      (fun s => tensor0SPullbackCLE 2 (φ s x).toLinearEquiv (U s x) v)
      (rawBundleConnLap (S.family.metric clock.time)
        ((CovariantDerivative.pullbackFiberwiseLinearEquiv
          (fun y => (φ clock.time y).toLinearEquiv) hφ.clm_bundle_map (LeviCivita (S.family.metric clock.time))).multilinear 2)
        (fun y => tensor0SPullbackCLE 2 (φ clock.time y).toLinearEquiv (U clock.time y)) x v) clock.time)
    (hWt : ∀ v, HasDerivAt
      (fun s => tensor0SPullbackCLE 1 (φ s x).toLinearEquiv (W s x) v)
      (rawBundleConnLap (S.family.metric clock.time)
        ((CovariantDerivative.pullbackFiberwiseLinearEquiv
          (fun y => (φ clock.time y).toLinearEquiv) hφ.clm_bundle_map (LeviCivita (S.family.metric clock.time))).multilinear 1)
        (fun y => tensor0SPullbackCLE 1 (φ clock.time y).toLinearEquiv (W clock.time y)) x v +
      (1 / clock.elapsed : ℝ) * tensor0SPullbackCLE 1 (φ clock.time x).toLinearEquiv (W clock.time x) v) clock.time)
    (phi : Real → M → Real) (psi : Real → Real) (phi' psi' : Real)
    (hphi : HasDerivWithinAt (fun r => phi r x) phi' T clock.time)
    (hpsi : HasDerivWithinAt psi psi' T clock.time)
    (hh : ContMDiffAt I 𝓘(Real, Real) 2 (phi clock.time) x) :
    let q := pulledPerturbedTestQuadratic S clock gSource φ U W phi psi
    HasDerivWithinAt (fun r : Real => q r x)
        (derivWithin (fun r : Real => q r x) T clock.time) T clock.time ∧
      derivWithin (fun r : Real => q r x) T clock.time -
          laplacianAt (I := I) (flowG (I := I) S) clock.time
            (q clock.time) x =
        let B := basis.map (φ clock.time x).toLinearEquiv
        perturbedBlockReaction S clock B
          (fun i j => U clock.time x (vec2 (B i) (B j)))
          (fun i => W clock.time x (fun _ : Fin 1 => B i))
          (phi clock.time x) (psi clock.time)
          (phi' - laplacianAt (flowG S) clock.time (phi clock.time) x) psi' := by
  dsimp only
  have htJ : clock.time ∈ J := mem_of_mem_nhds hJ
  obtain ⟨hDW', hDU', hUt', hWt'⟩ := hamilton_test_jets_of_pullback
    gSource.toRiemannianMetric (S.family.metric clock.time) x clock.elapsed
    (metricRicci (S.family.metric clock.time) x) U W φ hφ
    (hiso clock.time htJ x) hode hDW hDU hUt hWt
  let B := basis.map (φ clock.time x).toLinearEquiv
  have hB : ∀ i j, (S.base.metric clock.time).inner x (B i) (B j) = if i = j then 1 else 0 :=
    fun i j => (hiso clock.time htJ x (basis i) (basis j)).trans (horth i j)
  obtain ⟨hqd, hqheat⟩ := hamilton_perturbed_harnack_block_exact_evolution_of_phi
    S hS clock ht x B hB U W hskew hDW' hDU' hUt' hWt'
    hT phi psi phi' psi' hphi hpsi hh
  let qOriginal := perturbedTestQuadratic S clock U W phi psi
  let qFixed := pulledPerturbedTestQuadratic S clock gSource φ U W phi psi
  have heq (r : ℝ) (hr : r ∈ J) (y : M) : qFixed r y = qOriginal r y :=
    pulledPerturbedTestQuadratic_eq S clock gSource φ U W phi psi r y (hiso r hr y)
  have hspace : qFixed clock.time = qOriginal clock.time := funext (heq clock.time htJ)
  have htime : (fun r => qFixed r x) =ᶠ[nhds clock.time] (fun r => qOriginal r x) := by
    filter_upwards [hJ] with r hr
    exact heq r hr x
  have hqdFixed := hqd.congr_of_eventuallyEq
    (htime.filter_mono nhdsWithin_le_nhds) (heq clock.time htJ x)
  refine ⟨hqdFixed.congr_deriv (hqdFixed.derivWithin hT).symm, ?_⟩
  change derivWithin (fun r => qFixed r x) T clock.time -
    laplacianAt (flowG S) clock.time (qFixed clock.time) x = _
  rw [hqdFixed.derivWithin hT, hspace]
  exact hqheat

theorem exists_hamilton_perturbed_harnack_block_evolution_lower_bound_within_pullback
    [I.Boundaryless] [T2Space M] (K S0 : Real) :
    ∃ C : Real, 0 ≤ C ∧ ∀
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (_ : IsSolutionOn S) (clock : HarnackClock) (_ : clock.time ∈ D.regular)
    (gSource : SmoothRiemannianMetric I M)
    {J : Set ℝ} (_ : J ∈ nhds clock.time)
    (x : M) {T : Set Real} (_ : UniqueDiffWithinAt Real T clock.time) {n : ℕ}
    (basis : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (_ : ∀ i j, gSource.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (U : ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2)
    (W : ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 1)
    (_ : ∀ X Y : TangentSpace I x,
      U clock.time x ![X, Y] = -U clock.time x ![Y, X])
    (φ : ℝ → ∀ y, TangentSpace I y ≃L[ℝ] TangentSpace I y)
    (hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
      (fun y => (⟨y, (φ clock.time y).toContinuousLinearMap⟩ :
        TotalSpace (E →L[ℝ] E) (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y))))
    (_ : ∀ r ∈ J, ∀ y X Y, (S.family.metric r).inner y (φ r y X) (φ r y Y) = gSource.inner y X Y)
    (_ : ∀ v, HasDerivAt (fun s => φ s x v)
      ((ricciEndAt (S.family.metric clock.time) (metricRicci (S.family.metric clock.time) x)).toContinuousLinearMap (φ clock.time x v)) clock.time)
    (_ : ∀ X Y,
      (CovariantDerivative.pullbackFiberwiseLinearEquiv
        (fun y => (φ clock.time y).toLinearEquiv) hφ.clm_bundle_map (LeviCivita (S.family.metric clock.time))).multilinear 1
        (fun y => tensor0SPullbackCLE 1 (φ clock.time y).toLinearEquiv (W clock.time y))
        x (φ clock.time x X) (fun _ => Y) = 0)
    (_ : ∀ X Y Z,
      (CovariantDerivative.pullbackFiberwiseLinearEquiv
        (fun y => (φ clock.time y).toLinearEquiv) hφ.clm_bundle_map (LeviCivita (S.family.metric clock.time))).multilinear 2
        (fun y => tensor0SPullbackCLE 2 (φ clock.time y).toLinearEquiv (U clock.time y))
        x (φ clock.time x X) (vec2 Y Z) =
      (1 / 2 : ℝ) *
        (tensor0SPullbackCLE 2 (φ clock.time x).toLinearEquiv (metricRicci (S.family.metric clock.time) x) ![X, Y] *
          tensor0SPullbackCLE 1 (φ clock.time x).toLinearEquiv (W clock.time x) (fun _ => Z) -
        tensor0SPullbackCLE 2 (φ clock.time x).toLinearEquiv (metricRicci (S.family.metric clock.time) x) ![X, Z] *
          tensor0SPullbackCLE 1 (φ clock.time x).toLinearEquiv (W clock.time x) (fun _ => Y)) +
      (1 / (4 * clock.elapsed) : ℝ) *
        (gSource.inner x X Y *
          tensor0SPullbackCLE 1 (φ clock.time x).toLinearEquiv (W clock.time x) (fun _ => Z) -
        gSource.inner x X Z *
          tensor0SPullbackCLE 1 (φ clock.time x).toLinearEquiv (W clock.time x) (fun _ => Y)))
    (_ : ∀ v, HasDerivAt
      (fun s => tensor0SPullbackCLE 2 (φ s x).toLinearEquiv (U s x) v)
      (rawBundleConnLap (S.family.metric clock.time)
        ((CovariantDerivative.pullbackFiberwiseLinearEquiv
          (fun y => (φ clock.time y).toLinearEquiv) hφ.clm_bundle_map (LeviCivita (S.family.metric clock.time))).multilinear 2)
        (fun y => tensor0SPullbackCLE 2 (φ clock.time y).toLinearEquiv (U clock.time y)) x v) clock.time)
    (_ : ∀ v, HasDerivAt
      (fun s => tensor0SPullbackCLE 1 (φ s x).toLinearEquiv (W s x) v)
      (rawBundleConnLap (S.family.metric clock.time)
        ((CovariantDerivative.pullbackFiberwiseLinearEquiv
          (fun y => (φ clock.time y).toLinearEquiv) hφ.clm_bundle_map (LeviCivita (S.family.metric clock.time))).multilinear 1)
        (fun y => tensor0SPullbackCLE 1 (φ clock.time y).toLinearEquiv (W clock.time y)) x v +
      (1 / clock.elapsed : ℝ) * tensor0SPullbackCLE 1 (φ clock.time x).toLinearEquiv (W clock.time x) v) clock.time)
    (phi : Real → M → Real) (psi : Real → Real) (phi' psi' : Real)
    (_ : HasDerivWithinAt (fun r => phi r x) phi' T clock.time)
    (_ : HasDerivWithinAt psi psi' T clock.time)
    (_ : ContMDiffAt I 𝓘(Real, Real) 2 (phi clock.time) x)
    (_ : ∀ k : Nat, k ≤ 2 →
      nablaKRm04NormSqIntrinsic (I := I) S k clock.time x ≤ K)
    (_ : clock.elapsed ≤ S0)
    (_ : 0 ≤ phi clock.time x)
    (_ : 0 ≤ psi clock.time) (_ : psi clock.time ≤ 1),
    let q := pulledPerturbedTestQuadratic S clock gSource φ U W phi psi
    let B := basis.map (φ clock.time x).toLinearEquiv
    let R : Fin n → Fin n → Fin n → Fin n → Real := fun a b c d =>
      S.base.rm04 clock.time x
        (vec4 (I := I) (B a) (B b) (B d) (B c))
    let P : Fin n → Fin n → Fin n → Real := fun a b c =>
      hamiltonPField (I := I) (S.base.metric clock.time) x
        (vec3 (I := I) (B a) (B b) (B c))
    let Mbar : Fin n → Fin n → Real := fun a b =>
      hamiltonMOriginField (I := I) clock.origin clock.time
        (S.base.metric clock.time) x (vec2 (I := I) (B a) (B b))
    let Uc : Fin n → Fin n → Real := fun a b =>
      U clock.time x (vec2 (I := I) (B a) (B b))
    let Wc : Fin n → Real := fun a => W clock.time x (fun _ => B a)
    let Lphi := phi' - laplacianAt (I := I) (flowG (I := I) S)
      clock.time (phi clock.time) x
    HasDerivWithinAt (fun r : Real => q r x)
        (derivWithin (fun r : Real => q r x) T clock.time) T clock.time ∧
      hamiltonBlockJ (hamiltonPerturbedCurvatureBlock R (psi clock.time)) P
          (hamiltonPerturbedMBlock clock Mbar (phi clock.time x)) Uc Wc +
        hamiltonBlockSigmaSquare
          (hamiltonPerturbedCurvatureBlock R (psi clock.time)) P Uc Wc +
        (Lphi / clock.elapsed + phi clock.time x / clock.elapsed ^ 2 -
            C * psi clock.time / clock.elapsed ^ 2 -
            C * phi clock.time x / clock.elapsed) * (∑ a, (Wc a) ^ 2) +
        (psi' - C * psi clock.time) * (∑ a, ∑ b, (Uc a b) ^ 2) ≤
      derivWithin (fun r : Real => q r x) T clock.time -
        laplacianAt (I := I) (flowG (I := I) S) clock.time (q clock.time) x := by
  obtain ⟨C, hC, hbound⟩ := exists_hamiltonPerturbedBlock_reaction_lower_bound
    (I := I) (M := M) K S0
  refine ⟨C, hC, ?_⟩
  intro D S hS clock ht gSource J hJ x T hT n basis horth U W hskew
    φ hφ hiso hode hDW hDU hUt hWt phi psi phi' psi' hphi hpsi hh
    hderiv helapsed hphiNonneg hpsiNonneg hpsiOne
  obtain ⟨hqd, hqe⟩ := hamilton_perturbed_harnack_block_evolution_within_pullback
    (I := I) S hS clock ht gSource hJ x hT basis horth U W hskew
    φ hφ hiso hode hDW hDU hUt hWt phi psi phi' psi' hphi hpsi hh
  refine ⟨hqd, ?_⟩
  dsimp only at hqe ⊢
  rw [hqe]
  let B := basis.map (φ clock.time x).toLinearEquiv
  have hB : ∀ i j, (S.base.metric clock.time).inner x (B i) (B j) =
      if i = j then 1 else 0 :=
    fun i j => (hiso clock.time (mem_of_mem_nhds hJ) x (basis i) (basis j)).trans
      (horth i j)
  exact hbound S hS clock ht x B hB (phi clock.time x)
    (phi' - laplacianAt (I := I) (flowG S) clock.time (phi clock.time) x)
    (psi clock.time) psi'
    (fun a b => U clock.time x (vec2 (I := I) (B a) (B b)))
    (fun a => W clock.time x (fun _ => B a))
    hderiv helapsed hphiNonneg hpsiNonneg hpsiOne
    (fun a b => by
      have hv (X Y : TangentSpace I x) : vec2 (I := I) X Y = ![X, Y] := by
        funext k
        fin_cases k <;> rfl
      simpa only [hv] using hskew (B a) (B b))

theorem exists_uhlenbeck_isometry_with_perturbed_hamilton_block_evolution_lower_bound
    [I.Boundaryless] [T2Space M] (K S0 : Real) :
    ∃ C : Real, 0 ≤ C ∧ ∀
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (_ : IsSolutionOn S)
    {J : Set ℝ} {s : ℝ} (_ : J.OrdConnected) (_ : s ∈ J)
    (_ : J ⊆ D.regular)
    (gSource : SmoothRiemannianMetric I M)
    (ι₀ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (_ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (ι₀ x).toContinuousLinearMap⟩ :
        TotalSpace (E →L[ℝ] E)
          (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))))
    (_ : ∀ x v w, (S.family.metric s).inner x (ι₀ x v) (ι₀ x w) =
      gSource.inner x v w),
    ∃ ι : ℝ → ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x,
      IsUhlenbeckFrame S J s gSource.toRiemannianMetric ι₀ ι ∧
      ∀ (clock : HarnackClock) (_ : clock.time ∈ J) (x : M)
        (U₀ : HamiltonHarnackTwoForm (TangentSpace I x))
        (W₀ : StrongDual ℝ (TangentSpace I x)),
        ∃ (U : ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2)
          (W : ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 1)
          (hι : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
            (fun y => (⟨y, (ι clock.time y).toContinuousLinearMap⟩ :
              TotalSpace (E →L[ℝ] E)
                (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y)))),
          IsFixedTestJet gSource.toRiemannianMetric (S.family.metric clock.time) x clock
            (metricRicci (S.family.metric clock.time) x) U₀ W₀ ι J U W hι ∧
          (J ∈ nhds clock.time → ∀
            {T : Set Real} (_ : UniqueDiffWithinAt Real T clock.time) {n : Nat}
            (basis : Module.Basis (Fin n) Real (TangentSpace I x))
            (_ : ∀ i j, gSource.inner x (basis i) (basis j) =
              if i = j then 1 else 0)
    (phi : Real → M → Real) (psi : Real → Real) (phi' psi' : Real)
    (_ : HasDerivWithinAt (fun r => phi r x) phi' T clock.time)
    (_ : HasDerivWithinAt psi psi' T clock.time)
    (_ : ContMDiffAt I 𝓘(Real, Real) 2 (phi clock.time) x)
    (_ : ∀ k : Nat, k ≤ 2 →
      nablaKRm04NormSqIntrinsic (I := I) S k clock.time x ≤ K)
    (_ : clock.elapsed ≤ S0)
    (_ : 0 ≤ phi clock.time x)
    (_ : 0 ≤ psi clock.time) (_ : psi clock.time ≤ 1),
    let q := pulledPerturbedTestQuadratic S clock gSource ι U W phi psi
    let B := basis.map (ι clock.time x).toLinearEquiv
    let R : Fin n → Fin n → Fin n → Fin n → Real := fun a b c d =>
      S.base.rm04 clock.time x
        (vec4 (I := I) (B a) (B b) (B d) (B c))
    let P : Fin n → Fin n → Fin n → Real := fun a b c =>
      hamiltonPField (I := I) (S.base.metric clock.time) x
        (vec3 (I := I) (B a) (B b) (B c))
    let Mbar : Fin n → Fin n → Real := fun a b =>
      hamiltonMOriginField (I := I) clock.origin clock.time
        (S.base.metric clock.time) x (vec2 (I := I) (B a) (B b))
    let Uc : Fin n → Fin n → Real := fun a b =>
      U clock.time x (vec2 (I := I) (B a) (B b))
    let Wc : Fin n → Real := fun a => W clock.time x (fun _ => B a)
    let Lphi := phi' - laplacianAt (I := I) (flowG (I := I) S)
      clock.time (phi clock.time) x
    HasDerivWithinAt (fun r : Real => q r x)
        (derivWithin (fun r : Real => q r x) T clock.time) T clock.time ∧
      hamiltonBlockJ (hamiltonPerturbedCurvatureBlock R (psi clock.time)) P
          (hamiltonPerturbedMBlock clock Mbar (phi clock.time x)) Uc Wc +
        hamiltonBlockSigmaSquare
          (hamiltonPerturbedCurvatureBlock R (psi clock.time)) P Uc Wc +
        (Lphi / clock.elapsed + phi clock.time x / clock.elapsed ^ 2 -
            C * psi clock.time / clock.elapsed ^ 2 -
            C * phi clock.time x / clock.elapsed) * (∑ a, (Wc a) ^ 2) +
        (psi' - C * psi clock.time) * (∑ a, ∑ b, (Uc a b) ^ 2) ≤
      derivWithin (fun r : Real => q r x) T clock.time -
        laplacianAt (I := I) (flowG (I := I) S) clock.time (q clock.time) x) := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_hamilton_perturbed_harnack_block_evolution_lower_bound_within_pullback
      (I := I) (M := M) K S0
  refine ⟨C, hC, ?_⟩
  intro D S hS J s hJ hs hJD gSource ι₀ hι₀ h₀
  obtain ⟨ι, hf, hjets⟩ :=
    exists_uhlenbeck_isometry_with_hamilton_test_jets S hS hJ hs hJD
      gSource.toRiemannianMetric ι₀ hι₀ h₀
  refine ⟨ι, hf, ?_⟩
  intro clock ht x U₀ W₀
  obtain ⟨U, W, hι, jet⟩ := hjets clock ht x U₀ W₀
  refine ⟨U, W, hι, jet, ?_⟩
  have horigSkew := jet.skew
  obtain ⟨_, _, _, _, hW, hDW, hDU, hUt, hWt, _⟩ := jet
  intro hnhds T hT n basis horth phi psi phi' psi' hphi hpsi hh
    hderiv helapsed hphiNonneg hpsiNonneg hpsiOne
  have hRicODE := fun v => (hf.hasDerivWithinAt ht x v).hasDerivAt hnhds
  apply hbound S hS clock (hJD ht) gSource hnhds x hT basis horth U W
    horigSkew ι hι hf.isometry hRicODE hDW
  · intro X Y Z
    simp only [hW]
    convert hDU X Y Z using 1
    rfl
  · intro v
    exact (hUt v).hasDerivAt hnhds
  · intro v
    exact (hWt v).hasDerivAt hnhds
  · exact hphi
  · exact hpsi
  · exact hh
  · exact hderiv
  · exact helapsed
  · exact hphiNonneg
  · exact hpsiNonneg
  · exact hpsiOne

theorem exists_uhlenbeck_isometry_with_perturbed_hamilton_block_upper_support
    [I.Boundaryless] [T2Space M] (K S0 : Real) :
    ∃ C : Real, 0 ≤ C ∧ ∀
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (_ : IsSolutionOn S)
    {J : Set ℝ} {s : ℝ} (_ : J.OrdConnected) (_ : s ∈ J)
    (_ : J ⊆ D.regular)
    (gSource : SmoothRiemannianMetric I M)
    (ι₀ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (_ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (ι₀ x).toContinuousLinearMap⟩ :
        TotalSpace (E →L[ℝ] E)
          (fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x))))
    (_ : ∀ x v w, (S.family.metric s).inner x (ι₀ x v) (ι₀ x w) =
      gSource.inner x v w),
    ∃ ι : ℝ → ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x,
      IsUhlenbeckFrame S J s gSource.toRiemannianMetric ι₀ ι ∧
      ∀ (clock : HarnackClock) (_ : clock.time ∈ J) (x : M)
        (U₀ : HamiltonHarnackTwoForm (TangentSpace I x))
        (W₀ : StrongDual ℝ (TangentSpace I x)),
        ∃ (U : ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 2)
          (W : ℝ → Tensor0SField (I := I) (M := M) (n := ∞) 1)
          (hι : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) 1
            (fun y => (⟨y, (ι clock.time y).toContinuousLinearMap⟩ :
              TotalSpace (E →L[ℝ] E)
                (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y)))),
          IsFixedTestJet gSource.toRiemannianMetric (S.family.metric clock.time) x clock
            (metricRicci (S.family.metric clock.time) x) U₀ W₀ ι J U W hι ∧
          (J ∈ nhds clock.time → ∀
            (stop : Real) (_ : clock.time ≤ stop) {n : Nat}
            (basis : Module.Basis (Fin n) Real (TangentSpace I x))
            (_ : ∀ i j, gSource.inner x (basis i) (basis j) =
              if i = j then 1 else 0)
    (phi phiBar : Real → M → Real) (psi : Real → Real) (phi' psi' : Real)
    (_ : HasDerivWithinAt (fun r => phiBar r x) phi' (Set.Ioc clock.origin stop) clock.time)
    (_ : HasDerivWithinAt psi psi' (Set.Ioc clock.origin stop) clock.time)
    (_ : ContMDiffAt I 𝓘(Real, Real) 2 (phiBar clock.time) x)
    (_ : ∀ k : Nat, k ≤ 2 →
      nablaKRm04NormSqIntrinsic (I := I) S k clock.time x ≤ K)
    (_ : clock.elapsed ≤ S0)
    (_ : 0 ≤ phi clock.time x)
    (_ : 0 ≤ psi clock.time) (_ : psi clock.time ≤ 1)
    (_ : phi clock.time x = phiBar clock.time x)
    (_ : ∀ᶠ z in 𝓝[(Set.Ioc clock.origin stop ×ˢ (Set.univ : Set M))]
      (clock.time, x), phi z.1 z.2 ≤ phiBar z.1 z.2),
    let q := fun f => pulledPerturbedTestQuadratic S clock gSource ι U W f psi
    let B := basis.map (ι clock.time x).toLinearEquiv
    let R : Fin n → Fin n → Fin n → Fin n → Real := fun a b c d =>
      S.base.rm04 clock.time x
        (vec4 (I := I) (B a) (B b) (B d) (B c))
    let P : Fin n → Fin n → Fin n → Real := fun a b c =>
      hamiltonPField (I := I) (S.base.metric clock.time) x
        (vec3 (I := I) (B a) (B b) (B c))
    let Mbar : Fin n → Fin n → Real := fun a b =>
      hamiltonMOriginField (I := I) clock.origin clock.time
        (S.base.metric clock.time) x (vec2 (I := I) (B a) (B b))
    let Uc : Fin n → Fin n → Real := fun a b =>
      U clock.time x (vec2 (I := I) (B a) (B b))
    let Wc : Fin n → Real := fun a => W clock.time x (fun _ => B a)
    let Lphi := phi' - laplacianAt (I := I) (flowG (I := I) S)
      clock.time (phiBar clock.time) x
    q phi clock.time x = q phiBar clock.time x ∧
    (∀ᶠ z in 𝓝[(Set.Ioc clock.origin stop ×ˢ (Set.univ : Set M))]
      (clock.time, x), q phi z.1 z.2 ≤ q phiBar z.1 z.2) ∧
    HasDerivWithinAt (fun r : Real => q phiBar r x)
        (derivWithin (fun r : Real => q phiBar r x) (Set.Ioc clock.origin stop) clock.time) (Set.Ioc clock.origin stop) clock.time ∧
      hamiltonBlockJ (hamiltonPerturbedCurvatureBlock R (psi clock.time)) P
          (hamiltonPerturbedMBlock clock Mbar (phi clock.time x)) Uc Wc +
        hamiltonBlockSigmaSquare
          (hamiltonPerturbedCurvatureBlock R (psi clock.time)) P Uc Wc +
        (Lphi / clock.elapsed + phi clock.time x / clock.elapsed ^ 2 -
            C * psi clock.time / clock.elapsed ^ 2 -
            C * phi clock.time x / clock.elapsed) * (∑ a, (Wc a) ^ 2) +
        (psi' - C * psi clock.time) * (∑ a, ∑ b, (Uc a b) ^ 2) ≤
      derivWithin (fun r : Real => q phiBar r x) (Set.Ioc clock.origin stop) clock.time -
        laplacianAt (I := I) (flowG (I := I) S) clock.time (q phiBar clock.time) x) := by
  obtain ⟨C, hC, hproducer⟩ :=
    exists_uhlenbeck_isometry_with_perturbed_hamilton_block_evolution_lower_bound
      (I := I) (M := M) K S0
  refine ⟨C, hC, ?_⟩
  intro D S hS J s hJ hs hJD gSource ι₀ hι₀ h₀
  obtain ⟨ι, hf, hjets⟩ :=
    hproducer S hS hJ hs hJD gSource ι₀ hι₀ h₀
  refine ⟨ι, hf, ?_⟩
  intro clock ht x U₀ W₀
  obtain ⟨U, W, hι, jet, hlower⟩ := hjets clock ht x U₀ W₀
  refine ⟨U, W, hι, jet, ?_⟩
  intro hnhds stop htstop n basis horth phi phiBar psi phi' psi' hphi hpsi hh
    hderiv helapsed hphiNonneg hpsiNonneg hpsiOne hcontact hupper
  have hphiBarNonneg : 0 ≤ phiBar clock.time x := by
    rw [← hcontact]
    exact hphiNonneg
  have hoper := hlower hnhds
    (uniqueDiffOn_Ioc clock.origin stop clock.time ⟨clock.origin_lt_time, htstop⟩)
    basis horth phiBar psi phi' psi' hphi hpsi hh hderiv helapsed
    hphiBarNonneg hpsiNonneg hpsiOne
  dsimp only [pulledPerturbedTestQuadratic] at hoper ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [hcontact]
  · filter_upwards [hupper, self_mem_nhdsWithin] with z hz hzT
    have hden : 0 ≤ z.1 - clock.origin := sub_nonneg.mpr hzT.1.1.le
    have hscaled :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hz hden)
        (normSq0S_nonneg gSource z.2 1
          (tensor0SPullbackCLE 1 (ι z.1 z.2).toLinearEquiv (W z.1 z.2)))
    linarith only [hscaled]
  · simpa only [hcontact] using hoper

end DifferentialGeometry.PDE.RicciFlow
