/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Evolution.Heat

/-! # The Hamilton evolution equations along Ricci flow -/

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open HamiltonHarnack

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Tensor.RicciIdentity
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem metricNabla2Rm04Field_eq_nablaKRm04Field_of_solution
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) :
    metricNabla2Rm04Field (I := I) (S.base.metric t) =
      nablaKRm04Field (I := I) S t 2 := by
  rfl

private theorem hamiltonCurvatureRicciRoughLaplacianField_apply_orthonormal_of_solution
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) {x : M}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric t).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (a b : Fin n) :
    hamiltonCurvatureRicciRoughLaplacianField
        (I := I) (S.base.metric t) x
        (vec2 (I := I) (basis a) (basis b)) =
      ∑ c : Fin n, ∑ d : Fin n,
        (hamiltonRmRoughLaplacianField (I := I) S t x
              (vec4 (I := I) (basis a) (basis c) (basis d) (basis b)) *
            metricRicci (I := I) (M := M) (S.base.metric t) x
              (vec2 (I := I) (basis c) (basis d)) +
          S.base.rm04 t x
              (vec4 (I := I) (basis a) (basis c) (basis d) (basis b)) *
            metricTraceFirstTwoField (I := I) (M := M) (S.base.metric t)
              (metricNabla2Ric (I := I) (M := M) (S.base.metric t)) x
                (vec2 (I := I) (basis c) (basis d)) +
          2 * ∑ e : Fin n,
            nablaRm04Field (I := I) S t x
                (vec5 (I := I) (basis e)
                  (basis a) (basis c) (basis d) (basis b)) *
              metricNablaRic (I := I) (M := M) (S.base.metric t) x
                (vec3 (I := I) (basis e) (basis c) (basis d))) := by
  have hRicLap (c d : Fin n) :
      metricTraceFirstTwoField (I := I) (M := M) (S.base.metric t)
          (metricNabla2Ric (I := I) (M := M) (S.base.metric t)) x
            (vec2 (I := I) (basis c) (basis d)) =
        ∑ e : Fin n,
          metricNabla2Ric (I := I) (M := M) (S.base.metric t) x
            (vec4 (I := I) (basis e) (basis e) (basis c) (basis d)) := by
    rw [metricTraceFirstTwoField_apply_orthonormal
      (I := I) (S.base.metric t) basis horth]
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    funext q
    fin_cases q <;> rfl
  rw [hamiltonCurvatureRicciRoughLaplacianField_apply_orthonormal
      (I := I) (S.base.metric t) basis horth a b,
    metricNabla2Rm04Field_eq_nablaKRm04Field_of_solution (I := I) S t]
  simp_rw [← hamiltonRmRoughLaplacianField_apply_orthonormal
    (I := I) S t basis horth, ← hRicLap]
  rw [metricNablaRm04Field_eq_nablaRm04Field (I := I) S t,
    SolutionFamily.rm04]

private theorem hamiltonCurvatureRicciAt_hasDerivWithinAt_oneTimeUhlenbeck
    [I.Boundaryless] [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric (t : Real)).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (a b : Fin n) :
    let R := hamiltonRmComponentOfSolution (I := I) S (t : Real) x basis
    let Ric := hamiltonRicciComponentOfSolution (I := I) S (t : Real) x basis
    HasDerivWithinAt
      (fun s : Real =>
        hamiltonCurvatureRicciAt (I := I) (S.base.metric s) x
          (vec2 (I := I)
            (oneTimeUhlenbeckVector
              (I := I) (S.base.metric (t : Real)) (t : Real) s (basis a))
            (oneTimeUhlenbeckVector
              (I := I) (S.base.metric (t : Real)) (t : Real) s (basis b))))
      (hamiltonCurvatureRicciRoughLaplacianField
            (I := I) (S.base.metric (t : Real)) x
              (vec2 (I := I) (basis a) (basis b)) +
        hamiltonCurvatureRicciHeatComponent R Ric
          (hamiltonNablaRmComponentOfSolution
            (I := I) S (t : Real) x basis)
          (hamiltonNablaRicciComponentOfSolution
            (I := I) S (t : Real) x basis) a b)
      D.carrier (t : Real) := by
  dsimp only
  have h := hamiltonCurvatureRicciAt_hasDerivWithinAt_oneTimeUhlenbeck_heat
    (I := I) S hS t x basis horth a b
  dsimp only at h
  refine h.congr_deriv ?_
  rw [hamiltonCurvatureRicciRoughLaplacianField_apply_orthonormal_of_solution
    (I := I) S (t : Real) basis horth a b]
  unfold hamiltonCurvatureRicciHeatComponent
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold hamiltonRmComponentOfSolution hamiltonRicciComponentOfSolution
    hamiltonNablaRmComponentOfSolution hamiltonNablaRicciComponentOfSolution
  ring

private theorem hamiltonMAt_hasDerivWithinAt_oneTimeUhlenbeck_heat
    [I.Boundaryless] [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (clock : HarnackClock) (ht : clock.time ∈ D.regular)
    (x : M) (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (a b : Fin n) :
    let R := fun i j k l => S.base.rm04 clock.time x
      (vec4 (I := I) (basis i) (basis j) (basis k) (basis l))
    let Ric := fun i j => metricRicci (I := I) (M := M)
      (S.base.metric clock.time) x (vec2 (I := I) (basis i) (basis j))
    HasDerivWithinAt
      (fun s : Real => hamiltonMOriginField clock.origin s (S.base.metric s) x
        (vec2 (oneTimeUhlenbeckVector (S.base.metric clock.time) clock.time s (basis a))
          (oneTimeUhlenbeckVector (S.base.metric clock.time) clock.time s (basis b))))
      (hamiltonDivPRoughLaplacianField
            (I := I) (S.base.metric clock.time) x
              (vec2 (I := I) (basis a) (basis b)) +
          hamiltonCurvatureRicciRoughLaplacianField
            (I := I) (S.base.metric clock.time) x
              (vec2 (I := I) (basis a) (basis b)) +
          (1 / (2 * clock.elapsed)) *
            metricTraceFirstTwoField (I := I) (M := M)
              (S.base.metric clock.time)
              (metricNabla2Ric (I := I) (M := M)
                (S.base.metric clock.time)) x
                (vec2 (I := I) (basis a) (basis b)) +
        hamiltonMHeatComponent clock R Ric
          (hamiltonNablaRmComponentOfSolution
            (I := I) S clock.time x basis)
          (hamiltonNablaRicciComponentOfSolution
            (I := I) S clock.time x basis)
          (hamiltonNablaPComponentOfSolution
            (I := I) S clock.time x basis)
          (hamiltonNablaPTimeComponentOfSolution
            (I := I) S clock.time x basis)
          (hamiltonNabla3PComponentOfSolution
            (I := I) S clock.time x basis) a b)
      D.carrier clock.time := by
  dsimp only
  let t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D :=
    ⟨clock.time, ht⟩
  have hDiv := hamiltonDivPAt_hasDerivWithinAt_oneTimeUhlenbeck_heat
    (I := I) S hS t x basis horth a b
  have hCurvature :=
    hamiltonCurvatureRicciAt_hasDerivWithinAt_oneTimeUhlenbeck
      (I := I) S hS t x basis horth a b
  dsimp only at hCurvature
  have hShift := hamiltonShiftedRicci_hasDerivWithinAt_oneTimeUhlenbeck_heat
    (I := I) S hS clock ht x basis horth a b
  simp only [hamiltonMOriginField_apply, Tensor0SSpace.add_apply,
    Tensor0SSpace.smul_apply, smul_eq_mul]
  have h := (hDiv.add hCurvature).add hShift
  refine h.congr_deriv ?_
  unfold hamiltonMHeatComponent
  unfold hamiltonRmComponentOfSolution hamiltonRicciComponentOfSolution
    hamiltonNablaRmComponentOfSolution hamiltonNablaRicciComponentOfSolution
    hamiltonNablaPComponentOfSolution hamiltonNablaPTimeComponentOfSolution
    hamiltonNabla3PComponentOfSolution
  ring

private theorem hamiltonNablaP_nablaHeat_components_of_solution
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric (t : Real)).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (q a b c : Fin n) :
    uhlenbeckNablaHeatPComponent
        (hamiltonRicciComponentOfSolution (I := I) S (t : Real) x basis)
        (hamiltonNablaRicciComponentOfSolution (I := I) S (t : Real) x basis)
        (hamiltonNablaPComponentOfSolution (I := I) S (t : Real) x basis)
        (hamiltonNablaPTimeComponentOfSolution
          (I := I) S (t : Real) x basis)
        (hamiltonNabla3PComponentOfSolution (I := I) S (t : Real) x basis)
        q a b c =
      hamiltonNablaPEvolutionReactionComponent
        (hamiltonRmComponentOfSolution (I := I) S (t : Real) x basis)
        (hamiltonRicciComponentOfSolution (I := I) S (t : Real) x basis)
        (hamiltonNablaRmComponentOfSolution (I := I) S (t : Real) x basis)
        (hamiltonNablaRicciComponentOfSolution (I := I) S (t : Real) x basis)
        (hamiltonNabla2RmComponentOfSolution (I := I) S (t : Real) x basis)
        (hamiltonNablaPComponentOfSolution (I := I) S (t : Real) x basis) q a b c := by
  let g := S.base.metric (t : Real)
  calc
    _ = totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          3 (metricCov (I := I) (M := M) g) (hamiltonPHeatField (I := I) g) x
        (vec4 (I := I) (basis q) (basis a) (basis b) (basis c)) :=
      uhlenbeckNablaHeatPComponent_eq_hamiltonPHeatFieldNabla_of_orthonormal
        (I := I) g basis horth q a b c
    _ = totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          3 (metricCov (I := I) (M := M) g)
          (hamiltonPEvolutionReactionField (I := I) g) x
        (vec4 (I := I) (basis q) (basis a) (basis b) (basis c)) := by
      rw [hamiltonPHeatField_eq_reaction (I := I) g]
    _ = metricNabla0S g (hamiltonPEvolutionReactionField g) x
          (vec4 (basis q) (basis a) (basis b) (basis c)) := rfl
    _ = hamiltonNablaPEvolutionReactionComponent
          (fun i j k l => metricRm04 (I := I) (M := M) g x
            (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
          (fun i j => metricRicci (I := I) (M := M) g x
            (vec2 (I := I) (basis i) (basis j)))
          (fun i j k l m => metricNablaRm04Field (I := I) g x
            (vec5 (I := I) (basis i) (basis j) (basis k) (basis l) (basis m)))
          (fun i j k => metricNablaRic (I := I) (M := M) g x
            (vec3 (I := I) (basis i) (basis j) (basis k)))
          (fun i j k l m r => metricNabla2Rm04Field (I := I) g x
            (vec6 (I := I) (basis i) (basis j) (basis k) (basis l) (basis m) (basis r)))
          (fun i j k l => hamiltonNablaPField (I := I) g x
            (vec4 (I := I) (basis i) (basis j) (basis k) (basis l))) q a b c :=
      hamiltonNablaPEvolutionReactionField_apply_orthonormal
        (I := I) g basis horth q a b c
    _ = _ := by
      rw [metricNabla2Rm04Field_eq_nablaKRm04Field_of_solution
        (I := I) S (t : Real)]
      have hslots (i j k l m r : Fin n) :
          vec6 (I := I) (basis i) (basis j) (basis k) (basis l) (basis m) (basis r) =
            Fin.cons (basis i)
              (vec5 (I := I) (basis j) (basis k) (basis l) (basis m) (basis r)) := by
        funext p
        fin_cases p <;> rfl
      simp_rw [hslots]
      unfold hamiltonRmComponentOfSolution hamiltonRicciComponentOfSolution
        hamiltonNablaRmComponentOfSolution hamiltonNablaRicciComponentOfSolution
        hamiltonNabla2RmComponentOfSolution hamiltonNablaPComponentOfSolution
      dsimp only [g]
      rw [SolutionFamily.rm04,
        metricNablaRm04Field_eq_nablaRm04Field (I := I) S (t : Real)]

private theorem hamiltonDivP_evolution_components_of_solution
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric (t : Real)).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (a b : Fin n) :
    hamiltonDivPHeatComponent
        (hamiltonRicciComponentOfSolution (I := I) S (t : Real) x basis)
        (hamiltonNablaRicciComponentOfSolution (I := I) S (t : Real) x basis)
        (hamiltonNablaPComponentOfSolution (I := I) S (t : Real) x basis)
        (hamiltonNablaPTimeComponentOfSolution (I := I) S (t : Real) x basis)
        (hamiltonNabla3PComponentOfSolution (I := I) S (t : Real) x basis) a b =
      hamiltonDivPEvolutionComponent
        (hamiltonRmComponentOfSolution (I := I) S (t : Real) x basis)
        (hamiltonRicciComponentOfSolution (I := I) S (t : Real) x basis)
        (hamiltonNablaRmComponentOfSolution (I := I) S (t : Real) x basis)
        (hamiltonNablaRicciComponentOfSolution (I := I) S (t : Real) x basis)
        (hamiltonNablaPComponentOfSolution (I := I) S (t : Real) x basis)
        (fun i j => hamiltonDivPAt (I := I) (S.base.metric (t : Real)) x
          (vec2 (I := I) (basis i) (basis j))) a b := by
  have hcore := hamilton_bianchi_trace_components_of_solution
    (I := I) S (t : Real) x basis horth
  exact hamiltonDivP_evolution
    (hamiltonRmComponentOfSolution (I := I) S (t : Real) x basis)
    (hamiltonRicciComponentOfSolution (I := I) S (t : Real) x basis)
    (hamiltonNablaRmComponentOfSolution (I := I) S (t : Real) x basis)
    (hamiltonNablaRicciComponentOfSolution (I := I) S (t : Real) x basis)
    (hamiltonNabla2RmComponentOfSolution (I := I) S (t : Real) x basis)
    (hamiltonNablaPComponentOfSolution (I := I) S (t : Real) x basis)
    (fun i j => hamiltonDivPAt (I := I) (S.base.metric (t : Real)) x
      (vec2 (I := I) (basis i) (basis j)))
    (hamiltonNablaPTimeComponentOfSolution (I := I) S (t : Real) x basis)
    (hamiltonNabla3PComponentOfSolution (I := I) S (t : Real) x basis)
    (hamilton_differentiated_P_identity_components_of_solution
      (I := I) S t x basis horth)
    (hamilton_gradient_P_identity_components_of_solution
      (I := I) S t x basis horth)
    (hamilton_contracted_curvature_derivative_components_of_solution
      (I := I) S (t : Real) x basis horth)
    (hamilton_rm_components_symm_of_solution (I := I) S t x basis)
    (hamilton_ricci_components_symm_of_solution
      (I := I) S (t : Real) x basis horth)
    (hamilton_nabla_ricci_components_symm_of_solution
      (I := I) S (t : Real) x basis)
    (hamilton_curvature_ricci_trace_components_of_solution
      (I := I) S t x basis horth)
    (fun d i j k l => hcore.2.1.2.1
      (basis d) (basis j) (basis i) (basis k) (basis l))
    (hamilton_curvature_second_derivative_commutator_components_of_solution
      (I := I) S t x basis horth)
    (hamilton_differentiated_curvature_divergence_components_of_solution
      (I := I) S (t : Real) x basis horth)
    (hamilton_nabla_P_components_skew_of_solution
      (I := I) S (t : Real) x basis)
    (hamiltonDivPComponentOfSolution_eq_hamiltonDivPAt_orthonormal
      (I := I) S (t : Real) x basis horth)
    (hamiltonNablaP_nablaHeat_components_of_solution
      (I := I) S t x basis horth) a b

theorem hamiltonDivP_evolution_of_ricci_flow
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric (t : Real)).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (a b : Fin n) :
    hamiltonDivPHeatComponent
        (fun i j => metricRicci (I := I) (M := M)
          (S.base.metric (t : Real)) x
          (vec2 (I := I) (basis i) (basis j)))
        (fun i j k => metricNablaRic (I := I) (M := M)
          (S.base.metric (t : Real)) x
          (vec3 (I := I) (basis i) (basis j) (basis k)))
        (fun i j k l => hamiltonNablaPField
          (I := I) (S.base.metric (t : Real)) x
          (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
        (fun i j k l => hamiltonNablaPTimeDerivativeField
          (I := I) (S.base.metric (t : Real)) x
          (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
        (fun i j k l m r => hamiltonNabla3PField
          (I := I) (S.base.metric (t : Real)) x
          (Fin.cons (basis i)
            (vec5 (I := I) (basis j) (basis k) (basis l) (basis m) (basis r))))
        a b =
      hamiltonDivPEvolutionComponent
        (fun i j k l => S.base.rm04 (t : Real) x
          (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
        (fun i j => metricRicci (I := I) (M := M)
          (S.base.metric (t : Real)) x
          (vec2 (I := I) (basis i) (basis j)))
        (fun i j k l m => nablaRm04Field (I := I) S (t : Real) x
          (vec5 (I := I) (basis i) (basis j) (basis k) (basis l) (basis m)))
        (fun i j k => metricNablaRic (I := I) (M := M)
          (S.base.metric (t : Real)) x
          (vec3 (I := I) (basis i) (basis j) (basis k)))
        (fun i j k l => hamiltonNablaPField
          (I := I) (S.base.metric (t : Real)) x
          (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
        (fun i j => hamiltonDivPAt (I := I) (S.base.metric (t : Real)) x
          (vec2 (I := I) (basis i) (basis j))) a b := by
  change hamiltonDivPHeatComponent
      (hamiltonRicciComponentOfSolution (I := I) S (t : Real) x basis)
      (hamiltonNablaRicciComponentOfSolution (I := I) S (t : Real) x basis)
      (hamiltonNablaPComponentOfSolution (I := I) S (t : Real) x basis)
      (hamiltonNablaPTimeComponentOfSolution (I := I) S (t : Real) x basis)
      (hamiltonNabla3PComponentOfSolution (I := I) S (t : Real) x basis) a b =
    hamiltonDivPEvolutionComponent
      (hamiltonRmComponentOfSolution (I := I) S (t : Real) x basis)
      (hamiltonRicciComponentOfSolution (I := I) S (t : Real) x basis)
      (hamiltonNablaRmComponentOfSolution (I := I) S (t : Real) x basis)
      (hamiltonNablaRicciComponentOfSolution (I := I) S (t : Real) x basis)
      (hamiltonNablaPComponentOfSolution (I := I) S (t : Real) x basis)
      (fun i j => hamiltonDivPAt (I := I) (S.base.metric (t : Real)) x
        (vec2 (I := I) (basis i) (basis j))) a b
  exact hamiltonDivP_evolution_components_of_solution
    (I := I) S t x basis horth a b

theorem hamiltonCurvatureRicci_evolution_of_ricci_flow
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (a b : Fin n) :
    hamiltonCurvatureRicciHeatComponent
        (fun i j k l => S.base.rm04 (t : Real) x
          (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
        (fun i j => metricRicci (I := I) (M := M)
          (S.base.metric (t : Real)) x
          (vec2 (I := I) (basis i) (basis j)))
        (fun i j k l m => nablaRm04Field (I := I) S (t : Real) x
          (vec5 (I := I) (basis i) (basis j) (basis k) (basis l) (basis m)))
        (fun i j k => metricNablaRic (I := I) (M := M)
          (S.base.metric (t : Real)) x
          (vec3 (I := I) (basis i) (basis j) (basis k))) a b =
      hamiltonCurvatureRicciEvolutionComponent
        (fun i j k l => S.base.rm04 (t : Real) x
          (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
        (fun i j => metricRicci (I := I) (M := M)
          (S.base.metric (t : Real)) x
          (vec2 (I := I) (basis i) (basis j)))
        (fun i j k l m => nablaRm04Field (I := I) S (t : Real) x
          (vec5 (I := I) (basis i) (basis j) (basis k) (basis l) (basis m)))
        (fun i j k => metricNablaRic (I := I) (M := M)
          (S.base.metric (t : Real)) x
          (vec3 (I := I) (basis i) (basis j) (basis k))) a b := by
  exact hamiltonCurvatureRicci_evolution
    (hamiltonRmComponentOfSolution (I := I) S (t : Real) x basis)
    (hamiltonRicciComponentOfSolution (I := I) S (t : Real) x basis)
    (hamiltonNablaRmComponentOfSolution (I := I) S (t : Real) x basis)
    (hamiltonNablaRicciComponentOfSolution (I := I) S (t : Real) x basis) a b

theorem hamiltonShiftedRicci_evolution_of_ricci_flow
    [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (clock : HarnackClock) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (a b : Fin n) :
    hamiltonShiftedRicciHeatComponent clock
        (fun i j k l => S.base.rm04 clock.time x
          (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
        (fun i j => metricRicci (I := I) (M := M)
          (S.base.metric clock.time) x
          (vec2 (I := I) (basis i) (basis j))) a b =
      hamiltonShiftedRicciEvolutionComponent clock
        (fun i j k l => S.base.rm04 clock.time x
          (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
        (fun i j => metricRicci (I := I) (M := M)
          (S.base.metric clock.time) x
          (vec2 (I := I) (basis i) (basis j)))
        (fun i j => hamiltonDivPAt (I := I) (S.base.metric clock.time) x
          (vec2 (I := I) (basis i) (basis j))) a b := by
  exact hamiltonShiftedRicci_evolution clock
    (hamiltonRmComponentOfSolution (I := I) S clock.time x basis)
    (hamiltonRicciComponentOfSolution (I := I) S clock.time x basis)
    (fun i j => hamiltonDivPAt (I := I) (S.base.metric clock.time) x
      (vec2 (I := I) (basis i) (basis j))) a b

theorem hamiltonP_evolution_covariantDerivative_of_ricci_flow
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric (t : Real)).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (q a b c : Fin n) :
    uhlenbeckNablaHeatPComponent
        (fun i j => metricRicci (I := I) (M := M) (S.base.metric (t : Real)) x
          (vec2 (I := I) (basis i) (basis j)))
        (fun i j k => metricNablaRic (I := I) (M := M)
          (S.base.metric (t : Real)) x
          (vec3 (I := I) (basis i) (basis j) (basis k)))
        (fun i j k l => hamiltonNablaPField (I := I) (S.base.metric (t : Real)) x
          (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
        (fun i j k l => hamiltonNablaPTimeDerivativeField
          (I := I) (S.base.metric (t : Real)) x
          (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
        (fun i j k l m r => hamiltonNabla3PField
          (I := I) (S.base.metric (t : Real)) x
          (Fin.cons (basis i)
            (vec5 (I := I) (basis j) (basis k) (basis l) (basis m) (basis r))))
        q a b c =
      hamiltonNablaPEvolutionReactionComponent
        (fun i j k l => S.base.rm04 (t : Real) x
          (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
        (fun i j => metricRicci (I := I) (M := M) (S.base.metric (t : Real)) x
          (vec2 (I := I) (basis i) (basis j)))
        (fun i j k l m => nablaRm04Field (I := I) S (t : Real) x
          (vec5 (I := I) (basis i) (basis j) (basis k) (basis l) (basis m)))
        (fun i j k => metricNablaRic (I := I) (M := M)
          (S.base.metric (t : Real)) x
          (vec3 (I := I) (basis i) (basis j) (basis k)))
        (fun i j k l m r => nablaKRm04Field (I := I) S (t : Real) 2 x
          (Fin.cons (basis i)
            (vec5 (I := I) (basis j) (basis k) (basis l) (basis m) (basis r))))
        (fun i j k l => hamiltonNablaPField (I := I) (S.base.metric (t : Real)) x
          (vec4 (I := I) (basis i) (basis j) (basis k) (basis l))) q a b c := by
  change uhlenbeckNablaHeatPComponent
      (hamiltonRicciComponentOfSolution (I := I) S (t : Real) x basis)
      (hamiltonNablaRicciComponentOfSolution (I := I) S (t : Real) x basis)
      (hamiltonNablaPComponentOfSolution (I := I) S (t : Real) x basis)
      (hamiltonNablaPTimeComponentOfSolution (I := I) S (t : Real) x basis)
      (hamiltonNabla3PComponentOfSolution (I := I) S (t : Real) x basis) q a b c =
    hamiltonNablaPEvolutionReactionComponent
      (hamiltonRmComponentOfSolution (I := I) S (t : Real) x basis)
      (hamiltonRicciComponentOfSolution (I := I) S (t : Real) x basis)
      (hamiltonNablaRmComponentOfSolution (I := I) S (t : Real) x basis)
      (hamiltonNablaRicciComponentOfSolution (I := I) S (t : Real) x basis)
      (hamiltonNabla2RmComponentOfSolution (I := I) S (t : Real) x basis)
      (hamiltonNablaPComponentOfSolution (I := I) S (t : Real) x basis) q a b c
  exact hamiltonNablaP_nablaHeat_components_of_solution
    (I := I) S t x basis horth q a b c

private theorem hamiltonM_evolution_components_of_solution
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (clock : HarnackClock) (ht : clock.time ∈ D.regular)
    (x : M) (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (a b : Fin n) :
    hamiltonMHeatComponent clock
        (hamiltonRmComponentOfSolution (I := I) S clock.time x basis)
        (hamiltonRicciComponentOfSolution (I := I) S clock.time x basis)
        (hamiltonNablaRmComponentOfSolution (I := I) S clock.time x basis)
        (hamiltonNablaRicciComponentOfSolution (I := I) S clock.time x basis)
        (hamiltonNablaPComponentOfSolution (I := I) S clock.time x basis)
        (hamiltonNablaPTimeComponentOfSolution (I := I) S clock.time x basis)
        (hamiltonNabla3PComponentOfSolution (I := I) S clock.time x basis) a b =
      hamiltonMEvolutionReactionComponent clock
        (hamiltonRmComponentOfSolution (I := I) S clock.time x basis)
        (hamiltonRicciComponentOfSolution (I := I) S clock.time x basis)
        (hamiltonNablaRicciComponentOfSolution (I := I) S clock.time x basis)
        (hamiltonNablaPComponentOfSolution (I := I) S clock.time x basis)
        (fun i j => hamiltonDivPAt (I := I) (S.base.metric clock.time) x
          (vec2 (I := I) (basis i) (basis j))) a b := by
  have hcore := hamilton_bianchi_trace_components_of_solution
    (I := I) S clock.time x basis horth
  exact hamiltonM_evolution clock
    (hamiltonRmComponentOfSolution (I := I) S clock.time x basis)
    (hamiltonRicciComponentOfSolution (I := I) S clock.time x basis)
    (hamiltonNablaRmComponentOfSolution (I := I) S clock.time x basis)
    (hamiltonNablaRicciComponentOfSolution (I := I) S clock.time x basis)
    (hamiltonNabla2RmComponentOfSolution (I := I) S clock.time x basis)
    (hamiltonNablaPComponentOfSolution (I := I) S clock.time x basis)
    (fun i j => hamiltonDivPAt (I := I) (S.base.metric clock.time) x
      (vec2 (I := I) (basis i) (basis j)))
    (hamiltonNablaPTimeComponentOfSolution (I := I) S clock.time x basis)
    (hamiltonNabla3PComponentOfSolution (I := I) S clock.time x basis)
    (hamilton_differentiated_P_identity_components_of_solution
      (I := I) S ⟨clock.time, ht⟩ x basis horth)
    (hamilton_gradient_P_identity_components_of_solution
      (I := I) S ⟨clock.time, ht⟩ x basis horth)
    (hamilton_contracted_curvature_derivative_components_of_solution
      (I := I) S clock.time x basis horth)
    (hamilton_rm_components_symm_of_solution
      (I := I) S ⟨clock.time, ht⟩ x basis)
    (hamilton_ricci_components_symm_of_solution
      (I := I) S clock.time x basis horth)
    (hamilton_nabla_ricci_components_symm_of_solution
      (I := I) S clock.time x basis)
    (hamilton_curvature_ricci_trace_components_of_solution
      (I := I) S ⟨clock.time, ht⟩ x basis horth)
    (fun d i j k l => hcore.2.1.2.1
      (basis d) (basis j) (basis i) (basis k) (basis l))
    (hamilton_curvature_second_derivative_commutator_components_of_solution
      (I := I) S ⟨clock.time, ht⟩ x basis horth)
    (hamilton_differentiated_curvature_divergence_components_of_solution
      (I := I) S clock.time x basis horth)
    (hamilton_nabla_P_components_skew_of_solution
      (I := I) S clock.time x basis)
    (hamiltonDivPComponentOfSolution_eq_hamiltonDivPAt_orthonormal
      (I := I) S clock.time x basis horth)
    (hamiltonNablaP_nablaHeat_components_of_solution
      (I := I) S ⟨clock.time, ht⟩ x basis horth) a b

theorem hamiltonM_evolution_of_ricci_flow
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (clock : HarnackClock) (ht : clock.time ∈ D.regular)
    (x : M) (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (a b : Fin n) :
    hamiltonMHeatComponent clock
        (fun i j k l => S.base.rm04 clock.time x
          (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
        (fun i j => metricRicci (I := I) (M := M)
          (S.base.metric clock.time) x
          (vec2 (I := I) (basis i) (basis j)))
        (fun i j k l m => nablaRm04Field (I := I) S clock.time x
          (vec5 (I := I) (basis i) (basis j) (basis k) (basis l) (basis m)))
        (fun i j k => metricNablaRic (I := I) (M := M)
          (S.base.metric clock.time) x
          (vec3 (I := I) (basis i) (basis j) (basis k)))
        (fun i j k l => hamiltonNablaPField
          (I := I) (S.base.metric clock.time) x
          (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
        (fun i j k l => hamiltonNablaPTimeDerivativeField
          (I := I) (S.base.metric clock.time) x
          (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
        (fun i j k l m r => hamiltonNabla3PField
          (I := I) (S.base.metric clock.time) x
          (Fin.cons (basis i)
            (vec5 (I := I) (basis j) (basis k) (basis l) (basis m) (basis r))))
        a b =
      hamiltonMEvolutionReactionComponent clock
        (fun i j k l => S.base.rm04 clock.time x
          (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
        (fun i j => metricRicci (I := I) (M := M)
          (S.base.metric clock.time) x
          (vec2 (I := I) (basis i) (basis j)))
        (fun i j k => metricNablaRic (I := I) (M := M)
          (S.base.metric clock.time) x
          (vec3 (I := I) (basis i) (basis j) (basis k)))
        (fun i j k l => hamiltonNablaPField
          (I := I) (S.base.metric clock.time) x
          (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
        (fun i j => hamiltonDivPAt (I := I) (S.base.metric clock.time) x
          (vec2 (I := I) (basis i) (basis j))) a b := by
  change hamiltonMHeatComponent clock
      (hamiltonRmComponentOfSolution (I := I) S clock.time x basis)
      (hamiltonRicciComponentOfSolution (I := I) S clock.time x basis)
      (hamiltonNablaRmComponentOfSolution (I := I) S clock.time x basis)
      (hamiltonNablaRicciComponentOfSolution (I := I) S clock.time x basis)
      (hamiltonNablaPComponentOfSolution (I := I) S clock.time x basis)
      (hamiltonNablaPTimeComponentOfSolution (I := I) S clock.time x basis)
      (hamiltonNabla3PComponentOfSolution (I := I) S clock.time x basis) a b =
    hamiltonMEvolutionReactionComponent clock
      (hamiltonRmComponentOfSolution (I := I) S clock.time x basis)
      (hamiltonRicciComponentOfSolution (I := I) S clock.time x basis)
      (hamiltonNablaRicciComponentOfSolution (I := I) S clock.time x basis)
      (hamiltonNablaPComponentOfSolution (I := I) S clock.time x basis)
      (fun i j => hamiltonDivPAt (I := I) (S.base.metric clock.time) x
        (vec2 (I := I) (basis i) (basis j))) a b
  exact hamiltonM_evolution_components_of_solution
    (I := I) S clock ht x basis horth a b

theorem hamiltonMOriginField_hasDerivWithinAt_moving
    [I.Boundaryless] [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (clock : HarnackClock) (ht : clock.time ∈ D.regular)
    (x : M) (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (a b : Fin n) :
    let R := fun i j k l => S.base.rm04 clock.time x
      (vec4 (I := I) (basis i) (basis j) (basis k) (basis l))
    let Ric := fun i j => metricRicci (I := I) (M := M)
      (S.base.metric clock.time) x (vec2 (I := I) (basis i) (basis j))
    HasDerivWithinAt
      (fun s : Real => hamiltonMOriginField clock.origin s (S.base.metric s) x
        (vec2 (oneTimeUhlenbeckVector (S.base.metric clock.time) clock.time s (basis a))
          (oneTimeUhlenbeckVector (S.base.metric clock.time) clock.time s (basis b))))
      (hamiltonDivPRoughLaplacianField
            (I := I) (S.base.metric clock.time) x
              (vec2 (I := I) (basis a) (basis b)) +
          hamiltonCurvatureRicciRoughLaplacianField
            (I := I) (S.base.metric clock.time) x
              (vec2 (I := I) (basis a) (basis b)) +
          (1 / (2 * clock.elapsed)) *
            metricTraceFirstTwoField (I := I) (M := M)
              (S.base.metric clock.time)
              (metricNabla2Ric (I := I) (M := M)
                (S.base.metric clock.time)) x
                (vec2 (I := I) (basis a) (basis b)) +
        hamiltonMEvolutionReactionComponent clock R Ric
          (fun i j k => metricNablaRic (I := I) (M := M)
            (S.base.metric clock.time) x
              (vec3 (I := I) (basis i) (basis j) (basis k)))
          (fun i j k l => hamiltonNablaPField
            (I := I) (S.base.metric clock.time) x
              (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
          (fun i j => hamiltonDivPAt
            (I := I) (S.base.metric clock.time) x
              (vec2 (I := I) (basis i) (basis j))) a b)
      D.carrier clock.time := by
  dsimp only
  have h := hamiltonMAt_hasDerivWithinAt_oneTimeUhlenbeck_heat
    (I := I) S hS clock ht x basis horth a b
  dsimp only at h
  have hEvolution := hamiltonM_evolution_of_ricci_flow
    (I := I) S clock ht x basis horth a b
  change hamiltonMHeatComponent clock
      (hamiltonRmComponentOfSolution (I := I) S clock.time x basis)
      (hamiltonRicciComponentOfSolution (I := I) S clock.time x basis)
      (hamiltonNablaRmComponentOfSolution (I := I) S clock.time x basis)
      (hamiltonNablaRicciComponentOfSolution (I := I) S clock.time x basis)
      (hamiltonNablaPComponentOfSolution (I := I) S clock.time x basis)
      (hamiltonNablaPTimeComponentOfSolution (I := I) S clock.time x basis)
      (hamiltonNabla3PComponentOfSolution (I := I) S clock.time x basis) a b =
    hamiltonMEvolutionReactionComponent clock
      (hamiltonRmComponentOfSolution (I := I) S clock.time x basis)
      (hamiltonRicciComponentOfSolution (I := I) S clock.time x basis)
      (hamiltonNablaRicciComponentOfSolution (I := I) S clock.time x basis)
      (hamiltonNablaPComponentOfSolution (I := I) S clock.time x basis)
      (fun i j => hamiltonDivPAt (I := I) (S.base.metric clock.time) x
        (vec2 (I := I) (basis i) (basis j))) a b at hEvolution
  unfold hamiltonRmComponentOfSolution hamiltonRicciComponentOfSolution
    hamiltonNablaRicciComponentOfSolution hamiltonNablaPComponentOfSolution
    at hEvolution
  unfold hamiltonNablaRicciComponentOfSolution hamiltonNablaPComponentOfSolution at h
  refine h.congr_deriv ?_
  exact congrArg (fun z : Real =>
    hamiltonDivPRoughLaplacianField
          (I := I) (S.base.metric clock.time) x
            (vec2 (I := I) (basis a) (basis b)) +
        hamiltonCurvatureRicciRoughLaplacianField
          (I := I) (S.base.metric clock.time) x
            (vec2 (I := I) (basis a) (basis b)) +
        (1 / (2 * clock.elapsed)) *
          metricTraceFirstTwoField (I := I) (M := M)
            (S.base.metric clock.time)
            (metricNabla2Ric (I := I) (M := M)
              (S.base.metric clock.time)) x
              (vec2 (I := I) (basis a) (basis b)) + z) hEvolution

theorem hamiltonMOriginField_rough_laplacian_component
    [T2Space M]
    {n : Nat}
    (origin time : Real) (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (a b : Fin n) :
    let derivs := CanonicalSpatialDerivs0S.ofSmoothConnection
      (metricCov g)
      (metricCov_smooth g)
      (hamiltonMOriginField (I := I) origin time g)
    metricTrace0S2TensorInBasis (I := I) basis
        (identityInvMetric (Idx := Fin n)) (derivs.nabla2A x)
        (vec2 (basis a) (basis b)) =
      hamiltonDivPRoughLaplacianField g x
          (vec2 (basis a) (basis b)) +
        hamiltonCurvatureRicciRoughLaplacianField g x
          (vec2 (basis a) (basis b)) +
        (1 / (2 * (time - origin))) *
          metricTraceFirstTwoField g
            (metricNabla2Ric g) x
            (vec2 (basis a) (basis b)) := by
  classical
  dsimp only
  let M₀ := hamiltonMOriginField origin time g
  let P₃ := hamiltonNabla3PField g
  let D₂ := metricTraceFirstTwoField g
    (Tensor0SField.domDomCongr ∞ (traceNablaShuffle 3)
      (Tensor0SField.domDomCongr ∞
        (frontExtendEquiv (traceNablaShuffle 2)) P₃))
  have hdiv : metricNabla0S g (metricNabla0S g (hamiltonDivPField g)) = D₂ := by
    rw [hamiltonDivPField, metricNabla0S_trace, metricNabla0S_trace,
      metricNabla0S_domDomCongr]
    rfl
  have hM : metricNabla0S g (metricNabla0S g M₀) =
      D₂ + hamiltonNabla2CurvatureRicciField g +
        (1 / (2 * (time - origin)) : Real) • metricNabla2Ric g := by
    simp only [M₀, hamiltonMOriginField, metricNabla0S_add, metricNabla0S_smul, hdiv]
    rfl
  change metricTrace0S2TensorInBasis basis (identityInvMetric (Idx := Fin n))
    (metricNabla0S g (metricNabla0S g M₀) x) (vec2 (basis a) (basis b)) = _
  have htrace (A : Tensor0SField (I := I) (M := M) ∞ 4) :
      metricTrace0S2TensorInBasis basis (identityInvMetric (Idx := Fin n)) (A x)
        (vec2 (basis a) (basis b)) =
      metricTraceFirstTwoField g A x (vec2 (basis a) (basis b)) := by
    rw [metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
      metricTraceFirstTwo0SAt_eq_sum_basis g basis (identityInvMetric (Idx := Fin n))
        (metricInverseInBasis_identity_of_orthonormal g basis horth),
      metricTrace0S2TensorInBasis_apply]
  rw [hM, htrace]
  have hD : metricTraceFirstTwoField g D₂ x (vec2 (basis a) (basis b)) =
      hamiltonDivPRoughLaplacianField g x (vec2 (basis a) (basis b)) := by
    simp only [D₂, P₃, hamiltonDivPRoughLaplacianField,
      metricTraceFirstTwoField_apply_orthonormal g basis horth,
      Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    funext q
    fin_cases q <;> rfl
  rw [← hD, hamiltonCurvatureRicciRoughLaplacianField]
  simp only [metricTraceFirstTwoField_apply_orthonormal g basis horth,
    ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.coe_smul,
    Pi.smul_apply, Tensor0SSpace.add_apply, Tensor0SSpace.smul_apply,
    smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]

theorem hamiltonMComponent_eq_hamiltonMAt_orthonormal
    [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (clock : HarnackClock) (ht : clock.time ∈ D.regular) (x : M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : forall i j,
      (S.family.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (a b : Idx) :
    hamiltonMComponent clock
      (fun i j k l => metricRm04 (I := I) (M := M)
        (S.family.metric clock.time) x
        (vec4 (basis i) (basis j) (basis k) (basis l)))
      (fun i j => metricRicci (I := I) (M := M)
        (S.family.metric clock.time) x (vec2 (basis i) (basis j)))
      (fun i j => hamiltonDivPAt (I := I) (S.family.metric clock.time) x
        (vec2 (basis i) (basis j))) a b =
      hamiltonMAt (I := I) clock (S.family.metric clock.time) x
        (vec2 (basis a) (basis b)) := by
  have hinv := metricInverseInBasis_of_orthonormal
    (I := I) (S.family.metric clock.time) basis horth
  rw [hamiltonMAt_apply (I := I) S hS clock ht x
      (basis a) (basis b)]
  unfold hamiltonMComponent hamiltonCurvatureRicciComponent
  dsimp
  have hcurv :
      (∑ c : Idx, ∑ d : Idx,
          metricRm04 (I := I) (M := M) (S.family.metric clock.time) x
              (vec4 (basis a) (basis c) (basis d) (basis b)) *
            metricRicci (I := I) (M := M) (S.family.metric clock.time) x
              (vec2 (basis c) (basis d))) =
        hamiltonCurvatureRicciAt (I := I) (S.family.metric clock.time) x
          (vec2 (basis a) (basis b)) := by
    rw [hamiltonCurvatureRicciAt_apply (I := I)
      (S.family.metric clock.time) basis
      (fun i j => if i = j then (1 : Real) else 0) hinv]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
  rw [hcurv]

theorem hamiltonBlock_coefficients_bound_of_curvature_derivative_bound
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (clock : HarnackClock) (ht : clock.time ∈ D.regular) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (K S0 : Real) (hS0 : 0 <= S0)
    (helapsed : clock.elapsed <= S0)
    (hderiv : forall k : Nat, k <= 2 ->
      nablaKRm04NormSqIntrinsic (I := I) S k clock.time x <= K) :
    let A := Real.sqrt K
    let N : Real := n
    let B := A + N * A + N * A +
      S0 * (N ^ 2 * A + N ^ 3 * A ^ 2) + N * A / 2
    0 <= B ∧
      (forall a b c d,
        |S.base.rm04 clock.time x
          (vec4 (I := I) (basis a) (basis b) (basis c) (basis d))| <= B) ∧
      (forall a b c,
        |hamiltonPComponent
          (fun i j k => metricNablaRic (I := I) (M := M)
            (S.base.metric clock.time) x
            (vec3 (I := I) (basis i) (basis j) (basis k))) a b c| <= B) ∧
      (forall a b,
        |hamiltonMComponent clock
          (fun i j k l => S.base.rm04 clock.time x
            (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
          (fun i j => metricRicci (I := I) (M := M)
            (S.base.metric clock.time) x
            (vec2 (I := I) (basis i) (basis j)))
          (fun i j => hamiltonDivPAt (I := I)
            (S.base.metric clock.time) x
            (vec2 (I := I) (basis i) (basis j))) a b| <=
          B / clock.elapsed) ∧
      (forall a b,
        |metricRicci (I := I) (M := M) (S.base.metric clock.time) x
          (vec2 (I := I) (basis a) (basis b))| <= B) := by
  let A := Real.sqrt K
  let N : Real := n
  let B := A + N * A + N * A +
    S0 * (N ^ 2 * A + N ^ 3 * A ^ 2) + N * A / 2
  change 0 <= B ∧
    (forall a b c d,
      |S.base.rm04 clock.time x
        (vec4 (I := I) (basis a) (basis b) (basis c) (basis d))| <= B) ∧
    (forall a b c,
      |hamiltonPComponent
        (fun i j k => metricNablaRic (I := I) (M := M)
          (S.base.metric clock.time) x
          (vec3 (I := I) (basis i) (basis j) (basis k))) a b c| <= B) ∧
    (forall a b,
      |hamiltonMComponent clock
        (fun i j k l => S.base.rm04 clock.time x
          (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
        (fun i j => metricRicci (I := I) (M := M)
          (S.base.metric clock.time) x
          (vec2 (I := I) (basis i) (basis j)))
        (fun i j => hamiltonDivPAt (I := I)
          (S.base.metric clock.time) x
          (vec2 (I := I) (basis i) (basis j))) a b| <=
        B / clock.elapsed) ∧
    (forall a b,
      |metricRicci (I := I) (M := M) (S.base.metric clock.time) x
        (vec2 (I := I) (basis a) (basis b))| <= B)
  have hA : 0 <= A := by
    dsimp [A]
    exact Real.sqrt_nonneg K
  have hComponent : forall (k : Nat), k <= 2 ->
      forall v : Fin (4 + k) -> TangentSpace I x,
        (forall q, (S.base.metric clock.time).inner x (v q) (v q) = 1) ->
        |nablaKRm04Field (I := I) S clock.time k x v| <= A := by
    intro k hk v hv
    have hcomp := DifferentialGeometry.Tensor0SBundle.abs_apply_le_sqrt_normSq0S
      (I := I) (S.base.metric clock.time) x (4 + k) basis horth
      (nablaKRm04Field (I := I) S clock.time k x) v
    have hprod :
        (∏ q : Fin (4 + k),
          Real.sqrt ((S.base.metric clock.time).inner x (v q) (v q))) = 1 := by
      apply Finset.prod_eq_one
      intro q _
      rw [hv q]
      norm_num
    rw [hprod, mul_one] at hcomp
    exact hcomp.trans (Real.sqrt_le_sqrt (hderiv k hk))
  have hRBound : forall a b c d : Fin n,
      |hamiltonRmComponentOfSolution (I := I) S clock.time x basis a b c d| <= A := by
    intro a b c d
    have hcomp := hComponent 0 (by omega)
      (vec4 (I := I) (basis a) (basis b) (basis c) (basis d)) (by
        intro q
        fin_cases q <;> simp [vec4, horth])
    simpa only [hamiltonRmComponentOfSolution, nablaKRm04Field_zero] using hcomp
  have hNablaRBound : forall e a b c d : Fin n,
      |hamiltonNablaRmComponentOfSolution
        (I := I) S clock.time x basis e a b c d| <= A := by
    intro e a b c d
    have hcomp := hComponent 1 (by omega)
      (vec5 (I := I) (basis e) (basis a) (basis b) (basis c) (basis d)) (by
        intro q
        fin_cases q <;> simp [vec5, horth])
    simpa only [hamiltonNablaRmComponentOfSolution, nablaKRm04Field,
      nablaRm04Field] using hcomp
  have hNabla2RBound : forall e f a b c d : Fin n,
      |hamiltonNabla2RmComponentOfSolution
        (I := I) S clock.time x basis e f a b c d| <= A := by
    intro e f a b c d
    let slots : Fin 6 -> Fin n := fun q =>
      if q = 0 then e else if q = 1 then f else if q = 2 then a else
        if q = 3 then b else if q = 4 then c else d
    have hcomp := hComponent 2 (by omega) (fun q => basis (slots q)) (by
      intro q
      rw [horth (slots q) (slots q)]
      simp)
    have hv : (fun q => basis (slots q)) =
        Fin.cons (basis e)
          (vec5 (I := I) (basis f) (basis a) (basis b) (basis c) (basis d)) := by
      funext q
      fin_cases q <;> rfl
    rw [hv] at hcomp
    exact hcomp
  have hcoeff := hamiltonBlock_coefficient_bounds clock
    (hamiltonRmComponentOfSolution (I := I) S clock.time x basis)
    (hamiltonRicciComponentOfSolution (I := I) S clock.time x basis)
    (hamiltonNablaRmComponentOfSolution (I := I) S clock.time x basis)
    (hamiltonNablaRicciComponentOfSolution (I := I) S clock.time x basis)
    (hamiltonNabla2RmComponentOfSolution (I := I) S clock.time x basis)
    (hamiltonNablaPComponentOfSolution (I := I) S clock.time x basis)
    A A A S0 hA hA hA hS0 helapsed hRBound hNablaRBound hNabla2RBound
    (hamilton_nabla_ricci_components_symm_of_solution
      (I := I) S clock.time x basis)
    (hamilton_curvature_ricci_trace_components_of_solution
      (I := I) S ⟨clock.time, ht⟩ x basis horth)
    (hamilton_contracted_curvature_derivative_components_of_solution
      (I := I) S clock.time x basis horth)
    (hamilton_differentiated_curvature_divergence_components_of_solution
      (I := I) S clock.time x basis horth)
  simp only [Fintype.card_fin] at hcoeff
  refine ⟨hcoeff.1, ?_, ?_, ?_, ?_⟩
  · intro a b c d
    exact hcoeff.2.1 a b c d
  · intro a b c
    exact hcoeff.2.2.1 a b c
  · intro a b
    have hM := hcoeff.2.2.2.1 a b
    change
      |hamiltonMComponent clock
        (hamiltonRmComponentOfSolution (I := I) S clock.time x basis)
        (hamiltonRicciComponentOfSolution (I := I) S clock.time x basis)
        (hamiltonDivPComponentOfSolution (I := I) S clock.time x basis) a b| <=
        B / clock.elapsed at hM
    unfold hamiltonMComponent hamiltonCurvatureRicciComponent at hM ⊢
    rw [hamiltonDivPComponentOfSolution_eq_hamiltonDivPAt_orthonormal
      (I := I) S clock.time x basis horth a b] at hM
    simpa only [hamiltonRmComponentOfSolution,
      hamiltonRicciComponentOfSolution] using hM
  · intro a b
    exact hcoeff.2.2.2.2 a b

theorem hamiltonPerturbedBlock_reaction_ge_of_curvature_derivative_bound
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (clock : HarnackClock) (ht : clock.time ∈ D.regular) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (K S0 B C phi Lphi psi psi' : Real)
    (hS0 : 0 <= S0) (helapsed : clock.elapsed <= S0)
    (hderiv : forall k : Nat, k <= 2 ->
      nablaKRm04NormSqIntrinsic (I := I) S k clock.time x <= K)
    (hB : B = Real.sqrt K + (n : Real) * Real.sqrt K +
      (n : Real) * Real.sqrt K +
      S0 * ((n : Real) ^ 2 * Real.sqrt K +
        (n : Real) ^ 3 * (Real.sqrt K) ^ 2) +
      (n : Real) * Real.sqrt K / 2)
    (hCphi : 2 * (B + 1) * (n : Real) ^ 3 <= C)
    (hCpsiW : 2 * B * S0 * (n : Real) ^ 3 +
      4 * B * S0 ^ 2 * (n : Real) ^ 4 +
      B * S0 ^ 2 * (n : Real) ^ 2 +
      4 * B ^ 2 * S0 ^ 2 * (n : Real) ^ 2 +
      (n : Real) ^ 2 <= C)
    (hCpsiU : 4 * B * (n : Real) ^ 3 +
      (8 * B + 4) * (n : Real) ^ 4 + B * (n : Real) +
      2 * B * (n : Real) ^ 2 + 1 <= C)
    (U : Fin n -> Fin n -> Real) (W : Fin n -> Real)
    (hU : forall a b, U a b = -U b a)
    (hphi : 0 <= phi) (hpsi : 0 <= psi) (hpsi1 : psi <= 1) :
    let R : Fin n -> Fin n -> Fin n -> Fin n -> Real :=
      fun a b c d => S.base.rm04 clock.time x
        (vec4 (I := I) (basis a) (basis b) (basis c) (basis d))
    let Ric : Fin n -> Fin n -> Real := fun a b =>
      metricRicci (I := I) (M := M) (S.base.metric clock.time) x
        (vec2 (I := I) (basis a) (basis b))
    let nablaR : Fin n -> Fin n -> Fin n -> Fin n -> Fin n -> Real :=
      fun e a b c d => nablaRm04Field (I := I) S clock.time x
        (vec5 (I := I) (basis e) (basis a) (basis b) (basis c) (basis d))
    let nablaRic : Fin n -> Fin n -> Fin n -> Real := fun a b c =>
      metricNablaRic (I := I) (M := M) (S.base.metric clock.time) x
        (vec3 (I := I) (basis a) (basis b) (basis c))
    let nablaP : Fin n -> Fin n -> Fin n -> Fin n -> Real :=
      fun e a b c =>
        metricNabla2Ric (I := I) (M := M) (S.base.metric clock.time) x
            (vec4 (I := I) (basis e) (basis a) (basis b) (basis c)) -
          metricNabla2Ric (I := I) (M := M) (S.base.metric clock.time) x
            (vec4 (I := I) (basis e) (basis b) (basis a) (basis c))
    hamiltonBlockHeatProduct
        (hamiltonPerturbedCurvatureBlock
          (fun a b c d => R a b d c) psi)
        (hamiltonPComponent nablaRic)
        (hamiltonPerturbedMBlock clock
          (hamiltonMComponent clock R Ric
            (fun a b => ∑ e, nablaP e e a b)) phi)
        (hamiltonPerturbedCurvatureBlock
          (fun a b c d => hamiltonRmReactionComponent R a b d c) psi')
        (hamiltonPEvolutionReactionComponent R Ric nablaR nablaRic)
        (hamiltonPerturbedMBlock clock
          (hamiltonMEvolutionReactionComponent clock R Ric nablaRic nablaP
            (fun a b => ∑ e, nablaP e e a b))
          (Lphi - phi / clock.elapsed))
        (fun e a b c d => nablaR e a b d c) nablaP
        (fun _ _ _ => 0)
        (hamiltonTestJetDU clock Ric
          (fun a b => if a = b then 1 else 0) W)
        (fun _ => 0) (fun _ _ => 0)
        (fun a => (1 / clock.elapsed) * W a) U W >=
      hamiltonBlockJ
          (hamiltonPerturbedCurvatureBlock
            (fun a b c d => R a b d c) psi)
          (hamiltonPComponent nablaRic)
          (hamiltonPerturbedMBlock clock
            (hamiltonMComponent clock R Ric
              (fun a b => ∑ e, nablaP e e a b)) phi) U W +
        hamiltonBlockSigmaSquare
          (hamiltonPerturbedCurvatureBlock
            (fun a b c d => R a b d c) psi)
          (hamiltonPComponent nablaRic) U W +
        (Lphi / clock.elapsed + phi / clock.elapsed ^ 2 -
            C * psi / clock.elapsed ^ 2 - C * phi / clock.elapsed) *
          (∑ a, (W a) ^ 2) +
        (psi' - C * psi) * (∑ a, ∑ b, (U a b) ^ 2) := by
  dsimp only
  let R := hamiltonRmComponentOfSolution (I := I) S clock.time x basis
  let Ric := hamiltonRicciComponentOfSolution (I := I) S clock.time x basis
  let nablaR :=
    hamiltonNablaRmComponentOfSolution (I := I) S clock.time x basis
  let nablaRic :=
    hamiltonNablaRicciComponentOfSolution (I := I) S clock.time x basis
  let nablaP : Fin n -> Fin n -> Fin n -> Fin n -> Real :=
    fun e a b c =>
      metricNabla2Ric (I := I) (M := M) (S.base.metric clock.time) x
          (vec4 (I := I) (basis e) (basis a) (basis b) (basis c)) -
        metricNabla2Ric (I := I) (M := M) (S.base.metric clock.time) x
          (vec4 (I := I) (basis e) (basis b) (basis a) (basis c))
  change hamiltonBlockHeatProduct
      (hamiltonPerturbedCurvatureBlock (fun a b c d => R a b d c) psi)
      (hamiltonPComponent nablaRic)
      (hamiltonPerturbedMBlock clock
        (hamiltonMComponent clock R Ric
          (fun a b => ∑ e, nablaP e e a b)) phi)
      (hamiltonPerturbedCurvatureBlock
        (fun a b c d => hamiltonRmReactionComponent R a b d c) psi')
      (hamiltonPEvolutionReactionComponent R Ric nablaR nablaRic)
      (hamiltonPerturbedMBlock clock
        (hamiltonMEvolutionReactionComponent clock R Ric nablaRic nablaP
          (fun a b => ∑ e, nablaP e e a b))
        (Lphi - phi / clock.elapsed))
      (fun e a b c d => nablaR e a b d c) nablaP (fun _ _ _ => 0)
      (hamiltonTestJetDU clock Ric
        (fun a b => if a = b then 1 else 0) W)
      (fun _ => 0) (fun _ _ => 0)
      (fun a => (1 / clock.elapsed) * W a) U W >= _
  have hcoeff := hamiltonBlock_coefficients_bound_of_curvature_derivative_bound
    (I := I) S clock ht x basis horth K S0 hS0 helapsed hderiv
  dsimp only at hcoeff
  rw [← hB] at hcoeff
  have hdiv : forall a b, (∑ e, nablaP e e a b) =
      hamiltonDivPAt (I := I) (S.base.metric clock.time) x
        (vec2 (I := I) (basis a) (basis b)) := by
    intro a b
    simpa only [nablaP, hamiltonDivPComponentOfSolution,
      hamiltonNablaPComponentOfSolution, hamiltonNablaPField_apply] using
      hamiltonDivPComponentOfSolution_eq_hamiltonDivPAt_orthonormal
        (I := I) S clock.time x basis horth a b
  have hRmetric : R = fun a b c d =>
      metricRm04 (I := I) (M := M) (S.family.metric clock.time) x
        (vec4 (I := I) (basis a) (basis b) (basis c) (basis d)) := by
    rfl
  have hRicmetric : Ric = fun a b =>
      metricRicci (I := I) (M := M) (S.family.metric clock.time) x
        (vec2 (I := I) (basis a) (basis b)) := by
    rfl
  have hDivmetric :
      (fun i j => hamiltonDivPAt (I := I) (S.base.metric clock.time) x
        (vec2 (I := I) (basis i) (basis j))) =
      fun i j => hamiltonDivPAt (I := I) (S.family.metric clock.time) x
        (vec2 (I := I) (basis i) (basis j)) := by
    rfl
  have hM : forall a b,
      hamiltonMComponent clock R Ric
          (fun i j => ∑ e, nablaP e e i j) a b =
        hamiltonMComponent clock R Ric
          (fun i j => ∑ e, nablaP e e i j) b a := by
    intro a b
    simp_rw [hdiv]
    rw [hRmetric, hRicmetric, hDivmetric,
      hamiltonMComponent_eq_hamiltonMAt_orthonormal
        (I := I) S hS clock ht x basis horth a b,
      hamiltonMComponent_eq_hamiltonMAt_orthonormal
        (I := I) S hS clock ht x basis horth b a]
    exact hamiltonMAt_symm (I := I) S clock ht x (basis a) (basis b)
  apply hamiltonPerturbedBlock_heat_product_ge clock R Ric nablaR nablaRic
    nablaP (fun _ _ _ => 0) phi Lphi psi psi' B S0 C U W
  · exact hamilton_rm_components_symm_of_solution
      (I := I) S ⟨clock.time, ht⟩ x basis
  · exact hamilton_nabla_rm_components_pair_symm_of_solution
      (I := I) S clock.time x basis horth
  · exact hamilton_ricci_components_symm_of_solution
      (I := I) S clock.time x basis horth
  · exact hamilton_nabla_ricci_components_symm_of_solution
      (I := I) S clock.time x basis
  · exact hamilton_curvature_ricci_trace_components_of_solution
      (I := I) S ⟨clock.time, ht⟩ x basis horth
  · exact hamilton_contracted_curvature_derivative_components_of_solution
      (I := I) S clock.time x basis horth
  · intro e a b c
    dsimp only [nablaP]
    ring
  · exact hM
  · exact hU
  · exact hcoeff.1
  · exact hphi
  · exact hpsi
  · exact hpsi1
  · exact helapsed
  · exact hcoeff.2.1
  · exact hcoeff.2.2.1
  · intro a b
    simp_rw [hdiv]
    exact hcoeff.2.2.2.1 a b
  · exact hcoeff.2.2.2.2
  · simpa using hCphi
  · simpa using hCpsiW
  · simpa using hCpsiU

end DifferentialGeometry.PDE.RicciFlow
