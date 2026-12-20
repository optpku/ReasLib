/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Uhlenbeck.Frame
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Evolution.TimeDerivative
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.MetricGauge
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.Laplacian.PullbackTensor
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.Laplacian.CovariantTensor

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open HamiltonHarnack
open Bundle
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

/-- A fixed-frame heat equation becomes a moving-frame equation when
each argument follows the Ricci endomorphism. Only the tensor at the base
point needs a time derivative. -/
theorem tensor0S_pullback_hasDerivWithinAt_of_fixed_heat
    {x : M} {n k : ℕ} {t : ℝ} {J : Set ℝ}
    (g : SmoothRiemannianMetric I M)
    (B : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0)
    (T : ℝ → Tensor0SField (I := I) (M := M) ∞ k)
    {Tdot : Tensor0SSpace k I x}
    (hT : HasDerivAt (fun s => T s x) Tdot t)
    {v : Fin k → ℝ → TangentSpace I x}
    (hv : ∀ i, HasDerivWithinAt (v i) (ricciSharp g x (v i t)) J t)
    {Q : ℝ}
    (hE : Tdot (fun i => v i t) -
        metricTrace0S2TensorInBasis B (identityInvMetric (Idx := Fin n))
          (metricNabla0S g (metricNabla0S g (T t)) x) (fun i => v i t) +
        covariantEndomorphismAction0S (T t x)
          (ricciEndAt g (metricRicci g x)).toContinuousLinearMap (fun i => v i t) = Q) :
    HasDerivWithinAt (fun s => T s x (fun i => v i s))
      (roughLap0SField g (T t) x (fun i => v i t) + Q) J t := by
  have hd := tensor0S_apply_hasDerivWithinAt (T := fun s => T s x)
    (Tdot := Tdot) hT.hasFDerivAt.hasFDerivWithinAt hv
  apply hd.congr_deriv
  rw [← roughLap0STensor_eq_metricTrace0S2TensorInBasis_orthonormal g B hB,
    ricciEndAt_metricRicci_eq_ricciSharp, covariantEndomorphismAction0S_apply] at hE
  exact (show ∀ d l r e : ℝ, d - l + r = e → d + r = l + e by
    intro d l r e heq
    linarith only [heq]) _ _ _ _ hE

theorem hamiltonP_pullback_components_hasDerivWithinAt_of_ricci_ode
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (t : D.RegularTime) (x : M)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (ι : ℝ → F ≃L[ℝ] TangentSpace I x) {J : Set ℝ}
    (hι : ∀ v, HasDerivWithinAt (fun s => ι s v)
      (ricciSharp (S.family.metric t) x (ι t v)) J t)
    (basis : Module.Basis (Fin n) ℝ F)
    (horth : ∀ i j, (S.family.metric t).inner x (ι t (basis i)) (ι t (basis j)) =
      if i = j then 1 else 0) (a b c : Fin n) :
    HasDerivWithinAt (fun s => hamiltonPAt (S.base.metric s) x
      (vec3 (ι s (basis a)) (ι s (basis b)) (ι s (basis c))))
      (roughLap0SField (S.family.metric t) (hamiltonPField (S.family.metric t)) x
          (vec3 (ι t (basis a)) (ι t (basis b)) (ι t (basis c))) +
        hamiltonPEvolutionReactionComponent
          (fun i j k l => S.base.rm04 t x
            (vec4 (ι t (basis i)) (ι t (basis j)) (ι t (basis k)) (ι t (basis l))))
          (fun i j => metricRicci (S.family.metric t) x
            (vec2 (ι t (basis i)) (ι t (basis j))))
          (fun i j k l m => nablaRm04Field S t x
            (vec5 (ι t (basis i)) (ι t (basis j)) (ι t (basis k))
              (ι t (basis l)) (ι t (basis m))))
          (fun i j k => metricNablaRic (S.family.metric t) x
            (vec3 (ι t (basis i)) (ι t (basis j)) (ι t (basis k)))) a b c) J t := by
  let B := basis.map (ι t).toLinearEquiv
  have hB : ∀ i j, (S.base.metric t).inner x (B i) (B j) =
      if i = j then 1 else 0 := horth
  have hevol := hamiltonP_fixed_heat_component_of_ricci_flow S hS t x B hB a b c
  dsimp only at hevol
  have hT := hamiltonPField_hasDerivAt S hS t x
  rw [(tensor0S_eval_hasDerivAt hT (vec3 (B a) (B b) (B c))).deriv] at hevol
  have hslots (s : ℝ) : (fun q => ι s (![basis a, basis b, basis c] q)) =
      vec3 (ι s (basis a)) (ι s (basis b)) (ι s (basis c)) := by
    funext q
    fin_cases q <;> rfl
  have hd := tensor0S_pullback_hasDerivWithinAt_of_fixed_heat
    (S.base.metric t) B hB (fun s => hamiltonPField (S.base.metric s)) hT
    (v := fun q s => ι s (![basis a, basis b, basis c] q))
    (fun q => hι _) (Q := _) (by simp only [hslots]; exact hevol)
  simp only [hslots] at hd
  exact hd

theorem hamiltonMOrigin_pullback_components_hasDerivWithinAt_of_ricci_ode
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (clock : HarnackClock) (ht : clock.time ∈ D.regular)
    (x : M) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (ι : ℝ → F ≃L[ℝ] TangentSpace I x) {J : Set ℝ}
    (hι : ∀ v, HasDerivWithinAt (fun s => ι s v)
      (ricciSharp (S.family.metric clock.time) x (ι clock.time v)) J clock.time)
    (basis : Module.Basis (Fin n) ℝ F)
    (horth : ∀ i j, (S.family.metric clock.time).inner x
      (ι clock.time (basis i)) (ι clock.time (basis j)) = if i = j then 1 else 0)
    (a b : Fin n) :
    HasDerivWithinAt (fun s => hamiltonMOriginField clock.origin s (S.base.metric s) x
      (vec2 (ι s (basis a)) (ι s (basis b))))
      (roughLap0SField (S.family.metric clock.time)
          (hamiltonMOriginField clock.origin clock.time (S.family.metric clock.time)) x
          (vec2 (ι clock.time (basis a)) (ι clock.time (basis b))) +
        hamiltonMEvolutionReactionComponent clock
          (fun i j k l => S.base.rm04 clock.time x
            (vec4 (ι clock.time (basis i)) (ι clock.time (basis j))
              (ι clock.time (basis k)) (ι clock.time (basis l))))
          (fun i j => metricRicci (S.family.metric clock.time) x
            (vec2 (ι clock.time (basis i)) (ι clock.time (basis j))))
          (fun i j k => metricNablaRic (S.family.metric clock.time) x
            (vec3 (ι clock.time (basis i)) (ι clock.time (basis j)) (ι clock.time (basis k))))
          (fun i j k l => hamiltonNablaPField (S.family.metric clock.time) x
            (vec4 (ι clock.time (basis i)) (ι clock.time (basis j))
              (ι clock.time (basis k)) (ι clock.time (basis l))))
          (fun i j => hamiltonDivPAt (S.family.metric clock.time) x
            (vec2 (ι clock.time (basis i)) (ι clock.time (basis j)))) a b) J clock.time := by
  let B := basis.map (ι clock.time).toLinearEquiv
  have hB : ∀ i j, (S.base.metric clock.time).inner x (B i) (B j) =
      if i = j then 1 else 0 := horth
  have hT := hamiltonMOriginField_hasDerivAt S hS clock ht x B hB
  have hevol := hamiltonM_fixedHeat_component S hS clock ht x B hB a b
  dsimp only at hevol
  rw [Tensor0SSpace.add_apply, Tensor0SSpace.sub_apply] at hevol
  have hslots (s : ℝ) : (fun q => ι s (![basis a, basis b] q)) =
      vec2 (ι s (basis a)) (ι s (basis b)) := by
    funext q
    fin_cases q <;> rfl
  have hd := tensor0S_pullback_hasDerivWithinAt_of_fixed_heat
    (S.base.metric clock.time) B hB (fun s => hamiltonMOriginField clock.origin s (S.base.metric s)) hT
    (v := fun q s => ι s (![basis a, basis b] q))
    (fun q => hι _) (Q := _) (by simp only [hslots]; exact hevol)
  simp only [hslots] at hd
  exact hd

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

theorem hamiltonP_pullback_components_hasDerivWithinAt_laplacian_of_ricci_ode
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (t : D.RegularTime) {n : ℕ}
    (ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x) {J : Set ℝ}
    (hι : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) 1
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι t x).toContinuousLinearMap))
    (x : M) (hode : ∀ v, HasDerivWithinAt (fun s => ι s x v)
      (ricciSharp (S.family.metric t) x (ι t x v)) J t)
    (basis : Module.Basis (Fin n) ℝ (V x))
    (horth : ∀ i j, (S.family.metric t).inner x (ι t x (basis i)) (ι t x (basis j)) =
      if i = j then 1 else 0) (a b c : Fin n) :
    HasDerivWithinAt (fun s => hamiltonPAt (S.base.metric s) x
      (fun q => ι s x (![basis a, basis b, basis c] q)))
      (rawBundleConnLap (S.family.metric t)
        (CovariantDerivative.multilinear
          (CovariantDerivative.pullbackFiberwiseLinearEquiv
            (fun y => (ι t y).toLinearEquiv) hι.clm_bundle_map
            (LeviCivita (S.family.metric t))) 3)
        (fun y => (hamiltonPField (S.family.metric t) y).compContinuousLinearMap
          (fun _ => (ι t y).toContinuousLinearMap)) x (![basis a, basis b, basis c]) +
        hamiltonPEvolutionReactionComponent
          (fun i j k l => S.base.rm04 t x
            (vec4 (ι t x (basis i)) (ι t x (basis j)) (ι t x (basis k)) (ι t x (basis l))))
          (fun i j => metricRicci (S.family.metric t) x
            (vec2 (ι t x (basis i)) (ι t x (basis j))))
          (fun i j k l m => nablaRm04Field S t x
            (vec5 (ι t x (basis i)) (ι t x (basis j)) (ι t x (basis k))
              (ι t x (basis l)) (ι t x (basis m))))
          (fun i j k => metricNablaRic (S.family.metric t) x
            (vec3 (ι t x (basis i)) (ι t x (basis j)) (ι t x (basis k)))) a b c) J t := by
  have hd := hamiltonP_pullback_components_hasDerivWithinAt_of_ricci_ode S hS t x
    (fun s => ι s x) hode basis horth a b c
  have hslots (s : ℝ) : (fun q => ι s x (![basis a, basis b, basis c] q)) =
      vec3 (ι s x (basis a)) (ι s x (basis b)) (ι s x (basis c)) := by
    funext q
    fin_cases q <;> rfl
  have hlap := rawBundleConnLap_multilinear_pullbackFiberwiseLinearEquiv
    (ι t) hι (S.family.metric t) (LeviCivita (S.family.metric t)) 3
    (T := fun y => hamiltonPField (S.family.metric t) y) (x := x)
    (((hamiltonPField (S.family.metric t)).contMDiff x).of_le
      (show (2 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top))
  rw [rawBundleConnLap_multilinear_eq_roughLap0SField] at hlap
  rw [hlap]
  convert hd using 1
  · funext s
    rw [hslots]
  · congr 1
    change roughLap0SField (S.family.metric t) (hamiltonPField (S.family.metric t)) x
      (fun q => ι t x (![basis a, basis b, basis c] q)) = _
    rw [hslots]

theorem hamiltonMOrigin_pullback_components_hasDerivWithinAt_laplacian_of_ricci_ode
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) (clock : HarnackClock) (ht : clock.time ∈ D.regular) {n : ℕ}
    (ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x) {J : Set ℝ}
    (hι : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) 1
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι clock.time x).toContinuousLinearMap))
    (x : M) (hode : ∀ v, HasDerivWithinAt (fun s => ι s x v)
      (ricciSharp (S.family.metric clock.time) x (ι clock.time x v)) J clock.time)
    (basis : Module.Basis (Fin n) ℝ (V x))
    (horth : ∀ i j, (S.family.metric clock.time).inner x
      (ι clock.time x (basis i)) (ι clock.time x (basis j)) = if i = j then 1 else 0)
    (a b : Fin n) :
    HasDerivWithinAt (fun s => hamiltonMOriginField clock.origin s (S.base.metric s) x
      (fun q => ι s x (![basis a, basis b] q)))
      (rawBundleConnLap (S.family.metric clock.time)
        (CovariantDerivative.multilinear
          (CovariantDerivative.pullbackFiberwiseLinearEquiv
            (fun y => (ι clock.time y).toLinearEquiv) hι.clm_bundle_map
            (LeviCivita (S.family.metric clock.time))) 2)
        (fun y => (hamiltonMOriginField clock.origin clock.time (S.family.metric clock.time) y).compContinuousLinearMap (fun _ => (ι clock.time y).toContinuousLinearMap)) x
          (![basis a, basis b]) +
        hamiltonMEvolutionReactionComponent clock
          (fun i j k l => S.base.rm04 clock.time x
            (vec4 (ι clock.time x (basis i)) (ι clock.time x (basis j))
              (ι clock.time x (basis k)) (ι clock.time x (basis l))))
          (fun i j => metricRicci (S.family.metric clock.time) x
            (vec2 (ι clock.time x (basis i)) (ι clock.time x (basis j))))
          (fun i j k => metricNablaRic (S.family.metric clock.time) x
            (vec3 (ι clock.time x (basis i)) (ι clock.time x (basis j)) (ι clock.time x (basis k))))
          (fun i j k l => hamiltonNablaPField (S.family.metric clock.time) x
            (vec4 (ι clock.time x (basis i)) (ι clock.time x (basis j))
              (ι clock.time x (basis k)) (ι clock.time x (basis l))))
          (fun i j => hamiltonDivPAt (S.family.metric clock.time) x
            (vec2 (ι clock.time x (basis i)) (ι clock.time x (basis j)))) a b) J clock.time := by
  have hd := hamiltonMOrigin_pullback_components_hasDerivWithinAt_of_ricci_ode S hS clock ht x
    (fun s => ι s x) hode basis horth a b
  have hslots (s : ℝ) : (fun q => ι s x (![basis a, basis b] q)) =
      vec2 (ι s x (basis a)) (ι s x (basis b)) := by
    funext q
    fin_cases q <;> rfl
  have hlap := rawBundleConnLap_multilinear_pullbackFiberwiseLinearEquiv
    (ι clock.time) hι (S.family.metric clock.time) (LeviCivita (S.family.metric clock.time)) 2
    (T := fun y => hamiltonMOriginField clock.origin clock.time (S.family.metric clock.time) y)
    (x := x)
    (((hamiltonMOriginField clock.origin clock.time (S.family.metric clock.time)).contMDiff x).of_le
      (show (2 : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top))
  rw [rawBundleConnLap_multilinear_eq_roughLap0SField] at hlap
  rw [hlap]
  convert hd using 1
  · funext s
    rw [hslots]
  · congr 1
    change roughLap0SField (S.family.metric clock.time)
      (hamiltonMOriginField clock.origin clock.time (S.family.metric clock.time)) x
      (fun q => ι clock.time x (![basis a, basis b] q)) = _
    rw [hslots]

end DifferentialGeometry.PDE.RicciFlow
