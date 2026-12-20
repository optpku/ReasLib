/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Matrix.InnerProduct

/-! # Heat identities for moving test fields -/

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open HamiltonHarnack

open Bundle
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Tensor.Coordinates
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
def HamiltonHarnack.hamiltonKTestScalar
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (U : Real → Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
    (r : Real) (y : M) : Real :=
  inner0S (I := I) ((flowG (I := I) S).metric r) y 4
    (hamiltonKField (I := I) S r y) ((U r y).product (U r y))

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
def HamiltonHarnack.hamiltonKNablaField
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) :
    Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 5 :=
  Tensor0SField.domDomCongr ∞ (frontExtendEquiv curvatureSlotSwap)
    (nablaRm04Field (I := I) S t)

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
def HamiltonHarnack.hamiltonKNabla2Field
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) :
    Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 6 :=
  Tensor0SField.domDomCongr ∞
    (frontExtendEquiv (frontExtendEquiv curvatureSlotSwap))
    (nablaKRm04Field (I := I) S t 2)

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
def HamiltonHarnack.hamiltonTestRicciAt
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (clock : HarnackClock) (x : M) : Tensor0SSpace 2 I x :=
  metricRicci (I := I) (M := M) (S.base.metric clock.time) x

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
def HamiltonHarnack.hamiltonTestRicciEndAt
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (clock : HarnackClock) (x : M) :
    TangentSpace I x →L[Real] TangentSpace I x :=
  (ricciEndAt (I := I) (S.base.metric clock.time)
    (hamiltonTestRicciAt (I := I) S clock x)).toContinuousLinearMap

omit [CompleteSpace E] [SigmaCompactSpace M] in
def HamiltonHarnack.hamiltonKFixedHeatAt
    {D : RealTimeInterval} {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (clock : HarnackClock) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x)) :
    Tensor0SSpace 4 I x :=
  hamiltonKTimeDerivativeAt (I := I) S clock.time x basis -
      metricTrace0S2TensorInBasis (I := I) basis
        (identityInvMetric (Idx := Fin n))
        (hamiltonKNabla2Field (I := I) S clock.time x) +
    covariantEndomorphismAction0S (I := I)
      (hamiltonKField (I := I) S clock.time x)
      (hamiltonTestRicciEndAt (I := I) S clock x)

omit [CompleteSpace E] [SigmaCompactSpace M] in
def HamiltonHarnack.hamiltonKTestScalarHeatAt
    {D : RealTimeInterval} {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (clock : HarnackClock) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (U : Real → Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2) : Real :=
  inner0SSquareFixedHeatAt (I := I) (flowG (I := I) S) clock.time x basis
    (hamiltonKFixedHeatAt (I := I) S clock x basis)
    (hamiltonKNablaField (I := I) S clock.time x)
    (hamiltonKField (I := I) S clock.time x)
    (metricNabla0S (S.base.metric clock.time) (U clock.time) x) (U clock.time x)

omit [CompleteSpace E] [SigmaCompactSpace M] in
private def hamiltonTestUTimeAt
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (clock : HarnackClock) (x : M)
    (U : Real → Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2) :
    Tensor0SSpace 2 I x :=
  let g := S.base.metric clock.time
  Geometry.Operator.roughLap0STensor (I := I) g
      (metricNabla0S (S.base.metric clock.time) (metricNabla0S (S.base.metric clock.time) (U clock.time)) x) -
    covariantEndomorphismAction0S (I := I) (U clock.time x)
      (ricciEndAt (I := I) g
        (metricRicci (I := I) (M := M) g x)).toContinuousLinearMap

omit [CompleteSpace E] [SigmaCompactSpace M] in
private def hamiltonTestWTimeAt
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (clock : HarnackClock) (x : M)
    (W : Real → Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1) :
    Tensor0SSpace 1 I x :=
  Geometry.Operator.roughLap0STensor (I := I) (S.base.metric clock.time)
      (metricNabla0S (S.base.metric clock.time) (metricNabla0S (S.base.metric clock.time) (W clock.time)) x) +
    (1 / clock.elapsed : Real) • W clock.time x -
    covariantEndomorphismAction0S (I := I) (W clock.time x)
      (hamiltonTestRicciEndAt (I := I) S clock x)

omit [CompleteSpace E] [SigmaCompactSpace M] in
def HamiltonHarnack.hamiltonPFixedHeatAt
    {D : RealTimeInterval} {n : Nat}
    (S : SolutionOn (I := I) (M := M) D) (clock : HarnackClock) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x)) :
    Tensor0SSpace 3 I x :=
  deriv (fun r => hamiltonPField (S.base.metric r) x) clock.time -
      metricTrace0S2TensorInBasis (I := I) basis
        (identityInvMetric (Idx := Fin n))
        (hamiltonNabla2PField (S.base.metric clock.time) x) +
    covariantEndomorphismAction0S (I := I)
      (hamiltonPField (I := I) (S.base.metric clock.time) x)
      (hamiltonTestRicciEndAt (I := I) S clock x)

omit [CompleteSpace E] [SigmaCompactSpace M] in
def HamiltonHarnack.hamiltonMFixedHeatAt
    {D : RealTimeInterval} {n : Nat}
    (S : SolutionOn (I := I) (M := M) D) (clock : HarnackClock) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x)) :
    Tensor0SSpace 2 I x :=
  deriv (fun r => hamiltonMOriginField clock.origin r (S.base.metric r) x) clock.time -
      metricTrace0S2TensorInBasis (I := I) basis
        (identityInvMetric (Idx := Fin n))
        (metricNabla0S (S.base.metric clock.time) (metricNabla0S (S.base.metric clock.time) (hamiltonMOriginField clock.origin clock.time (S.base.metric clock.time))) x) +
    covariantEndomorphismAction0S (I := I)
      (hamiltonMOriginField (I := I) clock.origin clock.time
        (S.base.metric clock.time) x)
      (hamiltonTestRicciEndAt (I := I) S clock x)

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
def HamiltonHarnack.hamiltonPTestScalar
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (U : Real → Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
    (W : Real → Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1)
    (r : Real) (y : M) : Real :=
  inner0S (I := I) ((flowG (I := I) S).metric r) y 3
    (hamiltonPField (I := I) (S.base.metric r) y)
    ((U r y).product (W r y))

omit [CompleteSpace E] [SigmaCompactSpace M] in
def HamiltonHarnack.hamiltonPTestScalarHeatAt
    {D : RealTimeInterval} {n : Nat}
    (S : SolutionOn (I := I) (M := M) D) (clock : HarnackClock) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (U : Real → Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
    (W : Real → Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1) : Real :=
  inner0SProductFixedHeatAt (I := I) (flowG (I := I) S) clock.time x basis
    (hamiltonPFixedHeatAt (I := I) S clock x basis)
    (hamiltonPField (I := I) (S.base.metric clock.time) x)
    (hamiltonNablaPField (S.base.metric clock.time) x) 0
    (U clock.time x) (metricNabla0S (S.base.metric clock.time) (U clock.time) x)
    ((1 / clock.elapsed : Real) • W clock.time x)
    (W clock.time x) (metricNabla0S (S.base.metric clock.time) (W clock.time) x)

omit [CompleteSpace E] [SigmaCompactSpace M] in
def HamiltonHarnack.hamiltonMTestScalar
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (clock : HarnackClock)
    (W : Real → Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1)
    (r : Real) (y : M) : Real :=
  inner0S (I := I) ((flowG (I := I) S).metric r) y 2
    (hamiltonMOriginField (I := I) clock.origin r (S.base.metric r) y)
    ((W r y).product (W r y))

omit [CompleteSpace E] [SigmaCompactSpace M] in
def HamiltonHarnack.hamiltonMTestScalarHeatAt
    {D : RealTimeInterval} {n : Nat}
    (S : SolutionOn (I := I) (M := M) D) (clock : HarnackClock) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (W : Real → Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1) : Real :=
  inner0SProductFixedHeatAt (I := I) (flowG (I := I) S) clock.time x basis
    (hamiltonMFixedHeatAt (I := I) S clock x basis)
    (hamiltonMOriginField (I := I) clock.origin clock.time
      (S.base.metric clock.time) x)
    (metricNabla0S (S.base.metric clock.time) (hamiltonMOriginField clock.origin clock.time (S.base.metric clock.time)) x)
    ((1 / clock.elapsed : Real) • W clock.time x)
    (W clock.time x) (metricNabla0S (S.base.metric clock.time) (W clock.time) x)
    ((1 / clock.elapsed : Real) • W clock.time x)
    (W clock.time x) (metricNabla0S (S.base.metric clock.time) (W clock.time) x)

omit [SigmaCompactSpace M] in
private theorem hamiltonTestU_fixed_heat_zero
    {D : RealTimeInterval} {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (clock : HarnackClock) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (U : Real →
      Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2) :
    hamiltonTestUTimeAt (I := I) S clock x U -
        metricTrace0S2TensorInBasis (I := I) basis
          (identityInvMetric (Idx := Fin n))
          (metricNabla0S (S.base.metric clock.time) (metricNabla0S (S.base.metric clock.time) (U clock.time)) x) +
      covariantEndomorphismAction0S (I := I) (U clock.time x)
        (ricciEndAt (I := I) (S.base.metric clock.time)
          (metricRicci (I := I) (M := M)
            (S.base.metric clock.time) x)).toContinuousLinearMap = 0 := by
  rw [← roughLap0STensor_eq_metricTrace0S2TensorInBasis_orthonormal
    (I := I) (S.base.metric clock.time) basis horth
      (metricNabla0S (S.base.metric clock.time) (metricNabla0S (S.base.metric clock.time) (U clock.time)) x)]
  simp only [hamiltonTestUTimeAt]
  abel

omit [SigmaCompactSpace M] in
private theorem hamiltonTestW_fixed_heat
    {D : RealTimeInterval} {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (clock : HarnackClock) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (W : Real →
      Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1) :
    hamiltonTestWTimeAt (I := I) S clock x W -
        metricTrace0S2TensorInBasis (I := I) basis
          (identityInvMetric (Idx := Fin n))
          (metricNabla0S (S.base.metric clock.time) (metricNabla0S (S.base.metric clock.time) (W clock.time)) x) +
      covariantEndomorphismAction0S (I := I) (W clock.time x)
        (hamiltonTestRicciEndAt (I := I) S clock x) =
      (1 / clock.elapsed : Real) • W clock.time x := by
  rw [← roughLap0STensor_eq_metricTrace0S2TensorInBasis_orthonormal
    (I := I) (S.base.metric clock.time) basis horth
      (metricNabla0S (S.base.metric clock.time) (metricNabla0S (S.base.metric clock.time) (W clock.time)) x)]
  simp only [hamiltonTestWTimeAt]
  abel

omit [SigmaCompactSpace M] in
theorem HamiltonHarnack.hamiltonPFixedHeatAt_component
    [I.Boundaryless]
    {D : RealTimeInterval} {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (clock : HarnackClock) (ht : clock.time ∈ D.regular) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (a b c : Fin n) :
    hamiltonPFixedHeatAt (I := I) S clock x basis
        (vec3 (I := I) (basis a) (basis b) (basis c)) =
      hamiltonPEvolutionReactionComponent
        (fun i j k l => S.base.rm04 clock.time x
          (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
        (fun i j => metricRicci (I := I) (M := M)
          (S.base.metric clock.time) x
            (vec2 (I := I) (basis i) (basis j)))
        (fun i j k l m => nablaRm04Field (I := I) S clock.time x
          (vec5 (I := I) (basis i) (basis j) (basis k) (basis l)
            (basis m)))
        (fun i j k => metricNablaRic (I := I) (M := M)
          (S.base.metric clock.time) x
            (vec3 (I := I) (basis i) (basis j) (basis k))) a b c := by
  have htime := (tensor0S_eval_hasDerivAt (hamiltonPField_hasDerivAt S hS ⟨clock.time, ht⟩ x)
    (vec3 (basis a) (basis b) (basis c))).deriv.symm
  rw [hamiltonPFixedHeatAt, Tensor0SSpace.add_apply,
    Tensor0SSpace.sub_apply, htime]
  exact (hamiltonP_fixed_heat_component_of_ricci_flow
      (I := I) S hS ⟨clock.time, ht⟩ x basis horth a b c)

omit [SigmaCompactSpace M] in
theorem HamiltonHarnack.hamiltonMFixedHeatAt_component
    [I.Boundaryless]
    {D : RealTimeInterval} {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (clock : HarnackClock) (ht : clock.time ∈ D.regular) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (a b : Fin n) :
    hamiltonMFixedHeatAt (I := I) S clock x basis
        (vec2 (I := I) (basis a) (basis b)) =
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
        (fun i j => hamiltonDivPAt
          (I := I) (S.base.metric clock.time) x
            (vec2 (I := I) (basis i) (basis j))) a b := by
  exact (hamiltonM_fixedHeat_component
      (I := I) S hS clock ht x basis horth a b)

omit [SigmaCompactSpace M] in
private theorem hamiltonTestRicciAt_symm
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (clock : HarnackClock) (x : M) :
    ∀ X Y : TangentSpace I x,
      hamiltonTestRicciAt (I := I) S clock x (vec2 (I := I) X Y) =
        hamiltonTestRicciAt (I := I) S clock x (vec2 (I := I) Y X) := by
  intro X Y
  exact metricRicciAt_symm (I := I) (S.base.metric clock.time) x X Y

omit [SigmaCompactSpace M] in
private theorem hamiltonTestRicciEndAt_inner
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (clock : HarnackClock) (x : M) :
    ∀ X Y : TangentSpace I x,
      (S.base.metric clock.time).inner x
          (hamiltonTestRicciEndAt (I := I) S clock x X) Y =
        hamiltonTestRicciAt (I := I) S clock x (vec2 (I := I) X Y) := by
  intro X Y
  exact ricciEnd_inner (I := I) (S.base.metric clock.time)
    (hamiltonTestRicciAt (I := I) S clock x) X Y

omit [SigmaCompactSpace M] in
private theorem flowMetric_inner_hasDerivAt
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (clock : HarnackClock) (ht : clock.time ∈ D.regular) (x : M) :
    ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : Real => (S.base.metric r).inner x X Y)
        ((-2 : Real) *
          hamiltonTestRicciAt (I := I) S clock x (vec2 (I := I) X Y))
        clock.time := by
  intro X Y
  have hwithin := hS.equation ⟨clock.time, ht⟩ x X Y
  have hat := hwithin.hasDerivAt (D.regular_mem_nhds ht)
  simpa [hamiltonTestRicciAt, SolutionOn.ricci, SolutionOn.ricciAt,
    SolutionFamily.ricci, SolutionFamily.ricciAt, metricRicci,
    metricRicciAt] using hat

omit [SigmaCompactSpace M] [T2Space M] in
private theorem flowG_connection_smooth
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) :
    CovariantDerivative.ContMDiffCovariantDerivativeLocally
      ((flowG (I := I) S).connection t) (∞ : WithTop ℕ∞) := by
  simpa [flowG, SolutionFamily.connection, metricCov] using
    metricCov_smooth (I := I) (M := M) (S.base.metric t)

omit [SigmaCompactSpace M] in
theorem HamiltonHarnack.hamiltonTestU_normSq_evolution
    {D : RealTimeInterval} {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (clock : HarnackClock) (ht : clock.time ∈ D.regular) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      (S.base.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (U : Real →
      Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
    (hUtime : ∀ v : Fin 2 → TangentSpace I x,
      HasDerivAt (fun r : Real => U r x v)
        (hamiltonTestUTimeAt (I := I) S clock x U v) clock.time) :
    ∃ d : Real,
      HasDerivAt (fun r : Real =>
        normSq0S (I := I) ((flowG (I := I) S).metric r) x 2 (U r x)) d
          clock.time ∧
      d - laplacianAt (I := I) (flowG (I := I) S) clock.time
          (fun y : M => normSq0S (I := I)
            ((flowG (I := I) S).metric clock.time) y 2 (U clock.time y)) x =
        -2 * ∑ e : Fin n,
          inner0S (I := I) ((flowG (I := I) S).metric clock.time) x 2
            (tensor0SCurry (I := I) (M := M) 2 x
              (metricNabla0S (S.base.metric clock.time) (U clock.time) x) (basis e))
            (tensor0SCurry (I := I) (M := M) 2 x
              (metricNabla0S (S.base.metric clock.time) (U clock.time) x)
                (basis e)) := by
  obtain ⟨d, htime, hevolution⟩ :=
    normSq0S_time_deriv_sub_laplacianAt_of_fixed_heat
      (I := I) (G := flowG (I := I) S) (t := clock.time) (x := x)
      (hamiltonTestRicciAt (I := I) S clock x)
      (hamiltonTestRicciEndAt (I := I) S clock x) U
      (metricNabla0S (S.base.metric clock.time) (U clock.time))
      (metricNabla0S (S.base.metric clock.time) (metricNabla0S (S.base.metric clock.time) (U clock.time)))
      (hamiltonTestUTimeAt (I := I) S clock x U) 0
      (hamiltonTestRicciAt_symm (I := I) S clock x)
      (hamiltonTestRicciEndAt_inner (I := I) S clock x)
      (flowMetric_inner_hasDerivAt (I := I) S hS clock ht x) hUtime
      (metricNabla0S_realizes (S.base.metric clock.time) _)
      (metricNabla0S_realizes (S.base.metric clock.time) _)
      (flowG_connection_smooth (I := I) S clock.time) basis horth
      (hamiltonTestU_fixed_heat_zero (I := I) S clock x basis horth U)
  have hinnerZero : inner0S (I := I)
      ((flowG (I := I) S).metric clock.time) x 2
      0 (U clock.time x) = 0 := by
    simp [inner0S, MetricFiberData.inner]
  refine ⟨d, htime, ?_⟩
  rw [hevolution, hinnerZero]
  ring

omit [SigmaCompactSpace M] in
theorem HamiltonHarnack.hamiltonTestW_normSq_evolution
    {D : RealTimeInterval} {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (clock : HarnackClock) (ht : clock.time ∈ D.regular) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      (S.base.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (W : Real →
      Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1)
    (hWtime : ∀ v : Fin 1 → TangentSpace I x,
      HasDerivAt (fun r : Real => W r x v)
        (hamiltonTestWTimeAt (I := I) S clock x W v) clock.time)
    (hDW : totalNabla0SFun (I := I) (M := M) 1
      (metricCov (I := I) (M := M) (S.base.metric clock.time))
      (W clock.time) x = 0) :
    ∃ d : Real,
      HasDerivAt (fun r : Real =>
        normSq0S (I := I) ((flowG (I := I) S).metric r) x 1 (W r x)) d
          clock.time ∧
      d - laplacianAt (I := I) (flowG (I := I) S) clock.time
          (fun y : M => normSq0S (I := I)
            ((flowG (I := I) S).metric clock.time) y 1 (W clock.time y)) x =
        (2 / clock.elapsed) *
          normSq0S (I := I) ((flowG (I := I) S).metric clock.time) x 1
            (W clock.time x) := by
  obtain ⟨d, htime, hevolution⟩ :=
    normSq0S_time_deriv_sub_laplacianAt_of_fixed_heat
      (I := I) (G := flowG (I := I) S) (t := clock.time) (x := x)
      (hamiltonTestRicciAt (I := I) S clock x)
      (hamiltonTestRicciEndAt (I := I) S clock x) W
      (metricNabla0S (S.base.metric clock.time) (W clock.time))
      (metricNabla0S (S.base.metric clock.time) (metricNabla0S (S.base.metric clock.time) (W clock.time)))
      (hamiltonTestWTimeAt (I := I) S clock x W)
      ((1 / clock.elapsed : Real) • W clock.time x)
      (hamiltonTestRicciAt_symm (I := I) S clock x)
      (hamiltonTestRicciEndAt_inner (I := I) S clock x)
      (flowMetric_inner_hasDerivAt (I := I) S hS clock ht x) hWtime
      (metricNabla0S_realizes (S.base.metric clock.time) _)
      (metricNabla0S_realizes (S.base.metric clock.time) _)
      (flowG_connection_smooth (I := I) S clock.time) basis horth
      (hamiltonTestW_fixed_heat (I := I) S clock x basis horth W)
  have hWNabla : metricNabla0S (S.base.metric clock.time) (W clock.time) x = 0 := by
    exact hDW
  have hWcurry (e : Fin n) :
      tensor0SCurry (I := I) (M := M) 1 x
          (metricNabla0S (S.base.metric clock.time) (W clock.time) x) (basis e) = 0 := by
    rw [hWNabla]
    ext v
    simp
  have hsumZero :
      (∑ e : Fin n,
        inner0S (I := I) ((flowG (I := I) S).metric clock.time) x 1
          (tensor0SCurry (I := I) (M := M) 1 x
            (metricNabla0S (S.base.metric clock.time) (W clock.time) x) (basis e))
          (tensor0SCurry (I := I) (M := M) 1 x
            (metricNabla0S (S.base.metric clock.time) (W clock.time) x) (basis e))) = 0 := by
    simp only [hWcurry]
    simp [inner0S, MetricFiberData.inner]
  have hinnerSmul :
      inner0S (I := I) ((flowG (I := I) S).metric clock.time) x 1
          ((1 / clock.elapsed : Real) • W clock.time x) (W clock.time x) =
        (1 / clock.elapsed) *
          normSq0S (I := I) ((flowG (I := I) S).metric clock.time) x 1
            (W clock.time x) := by
    simp [inner0S, normSq0S, MetricFiberData.inner]
  refine ⟨d, htime, ?_⟩
  rw [hevolution, hinnerSmul, hsumZero]
  ring

omit [SigmaCompactSpace M] in
theorem HamiltonHarnack.hamiltonTestW_normSq_gradient_eq_zero
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (clock : HarnackClock) (x : M)
    (W : Real →
      Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1)
    (hDW : totalNabla0SFun (I := I) (M := M) 1
      (metricCov (I := I) (M := M) (S.base.metric clock.time))
      (W clock.time) x = 0) :
    gradientFun (I := I) (S.base.metric clock.time)
      (fun y : M => normSq0S (I := I) (S.base.metric clock.time) y 1
        (W clock.time y)) x = 0 := by
  let g := S.base.metric clock.time
  let cov := metricCov (I := I) (M := M) g
  let nablaW := metricNabla0S (S.base.metric clock.time) (W clock.time)
  have hcomp (a : M) (j : Fin (Module.finrank Real E)) :
      ContMDiffOn I 𝓘(Real, Real) ∞
        (fun y : M => W clock.time y
          (fun _ : Fin 1 => chartBasisVecFiber (I := I) a j y))
        (chartAt H a).source := by
    intro y hy
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hvec : ContMDiffAt I (I.prod 𝓘(Real, E)) ∞
        (fun z : M =>
          Bundle.TotalSpace.mk' E z
            (chartBasisVecFiber (I := I) a j z)) y :=
      (chartBasisVec_contMDiffOn (I := I) a j).contMDiffAt
        ((trivializationAt E (TangentSpace I) a).open_baseSet.mem_nhds (by
          rw [trivializationAt_baseSet_eq_chartAt_source (I := I) (M := M)]
          exact hy))
    exact TensorMultilinear.contMDiffAt_section_apply
      (𝕜 := Real) (I := I) (M := M) (n := 1) (x₀ := y) (T := W clock.time)
      ((W clock.time).contMDiff y)
      (v := fun _ : Fin 1 => fun z : M => chartBasisVecFiber (I := I) a j z)
      (fun _ => hvec)
  let Ysharp : (y : M) → TangentSpace I y := fun y =>
    cotangentSharp (I := I) g y (W clock.time y)
  have hY : MDiffAt (T% Ysharp) x := by
    simpa only [Ysharp] using
      cotangentSharp_gen_mdiffAt (I := I) g hcomp x
  have hmc : IsMetricCompatible (I := I) cov g := by
    simpa only [cov, g, metricCov] using
      leviCivitaConnectionOfMetric_isMetricCompatible
        (I := I) (S.base.metric clock.time)
  have hreal : TotalNabla0SRealizes 1 cov (W clock.time) nablaW := by
    exact metricNabla0S_realizes g _
  have hnabla : nablaW x = 0 := by
    exact hDW
  have hfun :
      (fun y : M => normSq0S (I := I) g y 1 (W clock.time y)) =
        fun y : M => g.inner y (Ysharp y) (Ysharp y) := by
    funext y
    rw [normSq0S_eq_inner, inner0S_one_eq_cotangent]
    rw [cotangentInner_eq_sharp]
  apply gradientFun_eq_zero_of_mfderiv_eq_zero (I := I)
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨X, hX⟩ := ContMDiffSection.exists_eq_at
    (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x v
  have hXdiff : MDiffAt (T% fun y : M => X y) x :=
    X.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hcovY : cov Ysharp x (X x) = 0 := by
    have hsharp := cotangentSharp_cov_eq_sharp_curry_of_mdiffAt
      (I := I) cov g hmc (W clock.time) nablaW hreal X x hY
    have hcurry :
        tensor0SCurry (I := I) (M := M) 1 x (nablaW x) (X x) = 0 := by
      rw [hnabla]
      simp only [map_zero, zero_apply]
    rw [hcurry] at hsharp
    have hzero : cotangentSharp (I := I) g x 0 = 0 := by
      change cotangentSharpLinear (I := I) g x 0 = 0
      exact map_zero _
    calc
      cov Ysharp x (X x) = cotangentSharp (I := I) g x 0 := by
        simpa only [Ysharp] using hsharp
      _ = 0 := hzero
  have hmetric := hmc.mvfderiv_inner (x := x) (X x) hY hY
  rw [hcovY] at hmetric
  rw [hfun]
  rw [← hX]
  apply (NormedSpace.fromTangentSpace (𝕜 := Real)
    (g.inner x (Ysharp x) (Ysharp x))).injective
  change mvfderiv (I := I)
    (fun y : M => g.inner y (Ysharp y) (Ysharp y)) x (X x) = 0
  simpa using hmetric

omit [SigmaCompactSpace M] in
private theorem hamiltonKFixedHeatAt_realizes
    {D : RealTimeInterval} {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (clock : HarnackClock) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x)) :
    hamiltonKTimeDerivativeAt (I := I) S clock.time x basis -
        metricTrace0S2TensorInBasis (I := I) basis
          (identityInvMetric (Idx := Fin n))
          (hamiltonKNabla2Field (I := I) S clock.time x) +
      covariantEndomorphismAction0S (I := I)
        (hamiltonKField (I := I) S clock.time x)
        (hamiltonTestRicciEndAt (I := I) S clock x) =
      hamiltonKFixedHeatAt (I := I) S clock x basis := by
  rfl

omit [SigmaCompactSpace M] in
theorem HamiltonHarnack.hamiltonK_test_tensor_scalar_evolution
    [I.Boundaryless]
    {D : RealTimeInterval} {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (clock : HarnackClock) (ht : clock.time ∈ D.regular)
    (x : M) (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      (S.base.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (U : Real →
      Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
    (hUtime : ∀ v : Fin 2 → TangentSpace I x,
      HasDerivAt (fun r : Real => U r x v)
        (hamiltonTestUTimeAt (I := I) S clock x U v) clock.time) :
    ∃ d : Real,
      HasDerivAt (fun r : Real => hamiltonKTestScalar (I := I) S U r x)
          d clock.time ∧
        d - laplacianAt (I := I) (flowG (I := I) S) clock.time
            (fun y => hamiltonKTestScalar (I := I) S U clock.time y) x =
          hamiltonKTestScalarHeatAt (I := I) S clock x basis U := by
  classical
  exact inner0S_square_time_deriv_sub_laplacianAt_of_fixed_heat_zero
      (I := I) (Idx := Fin n) (s := 2) (G := flowG (I := I) S)
      (t := clock.time) (x := x)
      (hamiltonTestRicciAt (I := I) S clock x)
      (hamiltonTestRicciEndAt (I := I) S clock x)
      (fun r => hamiltonKField (I := I) S r)
      (hamiltonKNablaField (I := I) S clock.time)
      (hamiltonKNabla2Field (I := I) S clock.time) U
      (metricNabla0S (S.base.metric clock.time) (U clock.time))
      (metricNabla0S (S.base.metric clock.time) (metricNabla0S (S.base.metric clock.time) (U clock.time)))
      (hamiltonKTimeDerivativeAt (I := I) S clock.time x basis)
      (hamiltonTestUTimeAt (I := I) S clock x U)
      (hamiltonKFixedHeatAt (I := I) S clock x basis)
      (hamiltonTestRicciAt_symm (I := I) S clock x)
      (hamiltonTestRicciEndAt_inner (I := I) S clock x)
      (flowMetric_inner_hasDerivAt (I := I) S hS clock ht x)
      (tensor0S_eval_hasDerivAt (hamiltonKField_hasDerivAt S hS ⟨clock.time, ht⟩ x basis horth))
      hUtime (hamiltonKField_nabla_realizes (I := I) S clock.time)
      (hamiltonKField_nabla2_realizes (I := I) S clock.time)
      (metricNabla0S_realizes (S.base.metric clock.time) _)
      (metricNabla0S_realizes (S.base.metric clock.time) _)
      (flowG_connection_smooth (I := I) S clock.time) basis horth
      (hamiltonTestU_fixed_heat_zero (I := I) S clock x basis horth U)
      (hamiltonKFixedHeatAt_realizes (I := I) S clock x basis)
      (hamiltonKField_nabla_curry_finAddFlip
        (I := I) S clock.time x basis horth)

omit [SigmaCompactSpace M] in
theorem HamiltonHarnack.hamiltonP_test_tensor_scalar_evolution
    [I.Boundaryless]
    {D : RealTimeInterval} {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (clock : HarnackClock) (ht : clock.time ∈ D.regular)
    (x : M) (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      (S.base.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (U : Real →
      Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
    (W : Real →
      Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1)
    (hUtime : ∀ v : Fin 2 → TangentSpace I x,
      HasDerivAt (fun r : Real => U r x v)
        (hamiltonTestUTimeAt (I := I) S clock x U v) clock.time)
    (hWtime : ∀ v : Fin 1 → TangentSpace I x,
      HasDerivAt (fun r : Real => W r x v)
        (hamiltonTestWTimeAt (I := I) S clock x W v) clock.time) :
    ∃ d : Real,
      HasDerivAt (fun r : Real =>
        hamiltonPTestScalar (I := I) S U W r x) d clock.time ∧
      d - laplacianAt (I := I) (flowG (I := I) S) clock.time
          (fun y => hamiltonPTestScalar (I := I) S U W clock.time y) x =
        hamiltonPTestScalarHeatAt (I := I) S clock x basis U W := by
  classical
  exact inner0S_product_time_deriv_sub_laplacianAt_of_fixed_heats
    (I := I) (p := 2) (q := 1) (Idx := Fin n)
    (G := flowG (I := I) S) (t := clock.time) (x := x)
    (hamiltonTestRicciAt (I := I) S clock x)
    (hamiltonTestRicciEndAt (I := I) S clock x)
    (fun r => hamiltonPField (I := I) (S.base.metric r))
    (hamiltonNablaPField (S.base.metric clock.time))
    (hamiltonNabla2PField (S.base.metric clock.time)) U
    (metricNabla0S (S.base.metric clock.time) (U clock.time))
    (metricNabla0S (S.base.metric clock.time) (metricNabla0S (S.base.metric clock.time) (U clock.time))) W
    (metricNabla0S (S.base.metric clock.time) (W clock.time))
    (metricNabla0S (S.base.metric clock.time) (metricNabla0S (S.base.metric clock.time) (W clock.time)))
    (deriv (fun r => hamiltonPField (S.base.metric r) x) clock.time)
    (hamiltonTestUTimeAt (I := I) S clock x U)
    (hamiltonTestWTimeAt (I := I) S clock x W)
    (hamiltonPFixedHeatAt (I := I) S clock x basis) 0
    ((1 / clock.elapsed : Real) • W clock.time x)
    (hamiltonTestRicciAt_symm (I := I) S clock x)
    (hamiltonTestRicciEndAt_inner (I := I) S clock x)
    (flowMetric_inner_hasDerivAt (I := I) S hS clock ht x)
    (tensor0S_eval_hasDerivAt (hamiltonPField_hasDerivAt S hS ⟨clock.time, ht⟩ x)) hUtime hWtime
    (metricNabla0S_realizes (S.base.metric clock.time) _)
    (metricNabla0S_realizes (S.base.metric clock.time) _)
    (metricNabla0S_realizes (S.base.metric clock.time) _)
    (metricNabla0S_realizes (S.base.metric clock.time) _)
    (metricNabla0S_realizes (S.base.metric clock.time) _)
    (metricNabla0S_realizes (S.base.metric clock.time) _)
    (flowG_connection_smooth (I := I) S clock.time) basis horth rfl
    (hamiltonTestU_fixed_heat_zero (I := I) S clock x basis horth U)
    (hamiltonTestW_fixed_heat (I := I) S clock x basis horth W)

omit [SigmaCompactSpace M] in
theorem HamiltonHarnack.hamiltonM_test_tensor_scalar_evolution
    [I.Boundaryless]
    {D : RealTimeInterval} {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (clock : HarnackClock) (ht : clock.time ∈ D.regular)
    (x : M) (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      (S.base.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (W : Real →
      Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1)
    (hWtime : ∀ v : Fin 1 → TangentSpace I x,
      HasDerivAt (fun r : Real => W r x v)
        (hamiltonTestWTimeAt (I := I) S clock x W v) clock.time) :
    ∃ d : Real,
      HasDerivAt (fun r : Real =>
        hamiltonMTestScalar (I := I) S clock W r x) d clock.time ∧
      d - laplacianAt (I := I) (flowG (I := I) S) clock.time
          (fun y => hamiltonMTestScalar (I := I) S clock W clock.time y) x =
        hamiltonMTestScalarHeatAt (I := I) S clock x basis W := by
  classical
  exact inner0S_product_time_deriv_sub_laplacianAt_of_fixed_heats
    (I := I) (p := 1) (q := 1) (Idx := Fin n)
    (G := flowG (I := I) S) (t := clock.time) (x := x)
    (hamiltonTestRicciAt (I := I) S clock x)
    (hamiltonTestRicciEndAt (I := I) S clock x)
    (fun r => hamiltonMOriginField (I := I) clock.origin r
      (S.base.metric r))
    (metricNabla0S (S.base.metric clock.time) (hamiltonMOriginField clock.origin clock.time (S.base.metric clock.time)))
    (metricNabla0S (S.base.metric clock.time) (metricNabla0S (S.base.metric clock.time) (hamiltonMOriginField clock.origin clock.time (S.base.metric clock.time)))) W
    (metricNabla0S (S.base.metric clock.time) (W clock.time))
    (metricNabla0S (S.base.metric clock.time) (metricNabla0S (S.base.metric clock.time) (W clock.time))) W
    (metricNabla0S (S.base.metric clock.time) (W clock.time))
    (metricNabla0S (S.base.metric clock.time) (metricNabla0S (S.base.metric clock.time) (W clock.time)))
    (deriv (fun r => hamiltonMOriginField clock.origin r (S.base.metric r) x) clock.time)
    (hamiltonTestWTimeAt (I := I) S clock x W)
    (hamiltonTestWTimeAt (I := I) S clock x W)
    (hamiltonMFixedHeatAt (I := I) S clock x basis)
    ((1 / clock.elapsed : Real) • W clock.time x)
    ((1 / clock.elapsed : Real) • W clock.time x)
    (hamiltonTestRicciAt_symm (I := I) S clock x)
    (hamiltonTestRicciEndAt_inner (I := I) S clock x)
    (flowMetric_inner_hasDerivAt (I := I) S hS clock ht x)
    (tensor0S_eval_hasDerivAt (hamiltonMOriginField_hasDerivAt S hS clock ht x basis horth))
    hWtime hWtime
    (metricNabla0S_realizes (S.base.metric clock.time) _)
    (metricNabla0S_realizes (S.base.metric clock.time) _)
    (metricNabla0S_realizes (S.base.metric clock.time) _)
    (metricNabla0S_realizes (S.base.metric clock.time) _)
    (metricNabla0S_realizes (S.base.metric clock.time) _)
    (metricNabla0S_realizes (S.base.metric clock.time) _)
    (flowG_connection_smooth (I := I) S clock.time) basis horth rfl
    (hamiltonTestW_fixed_heat (I := I) S clock x basis horth W)
    (hamiltonTestW_fixed_heat (I := I) S clock x basis horth W)

end DifferentialGeometry.PDE.RicciFlow
