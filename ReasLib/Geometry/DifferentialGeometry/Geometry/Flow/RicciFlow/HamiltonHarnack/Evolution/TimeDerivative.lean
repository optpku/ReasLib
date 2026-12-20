/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.ActualEvolution
import ReasLib.Geometry.DifferentialGeometry.Analysis.Calculus.MultilinearPullback

/-! # Time derivatives of the Harnack coefficients -/

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open HamiltonHarnack

open Bundle
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Tensor.Coordinates
open scoped _root_.Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

variable [CompleteSpace E] [T2Space M]

def HamiltonHarnack.hamiltonKField
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) :
    Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 4 :=
  Tensor0SField.domDomCongr ∞ curvatureSlotSwap (S.base.rm04 t)

theorem HamiltonHarnack.hamiltonMOriginField_eq_hamiltonMAt
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (clock : HarnackClock) (ht : clock.time ∈ D.regular) (x : M) :
    hamiltonMOriginField (I := I) clock.origin clock.time (S.base.metric clock.time) x =
      hamiltonMAt (I := I) clock (S.base.metric clock.time) x := by
  rw [hamiltonMOriginField_apply]
  exact (hamiltonMAt_eq_hamiltonDivPAt_add (I := I) S hS clock ht x).symm

omit [CompleteSpace E] [T2Space M] in
def HamiltonHarnack.hamiltonKTimeDerivativeAt
    {D : RealTimeInterval} {A : Type*} [Fintype A] [DecidableEq A]
    (S : SolutionOn (I := I) (M := M) D)
    (t : Real) (x : M)
    (basis : Module.Basis A Real (TangentSpace I x)) :
    Tensor0SSpace 4 I x :=
  (coordEquiv0S (I := I) basis _).symm
    (fun slots : Fin 4 → A =>
      let rmSlots := fun q : Fin 4 => slots (curvatureSlotSwap q)
      tensor0SComponent (I := I)
          (metricTrace0S2TensorInBasis (I := I) basis
            (identityInvMetric (Idx := A))
            (nablaKRm04Field (I := I) S t 2 x))
          (fun i => basis i) rmSlots +
        DifferentialGeometry.Geometry.Connection.hamiltonRmReact
          (fun q : Fin 4 → A =>
            S.base.rm04 t x (fun p => basis (q p))) rmSlots)

theorem HamiltonHarnack.hamiltonKField_hasDerivAt
    [I.Boundaryless]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (t : RealTimeInterval.RegularTime D) (x : M)
    {A : Type*} [Fintype A] [DecidableEq A]
    (basis : Module.Basis A Real (TangentSpace I x))
    (horth : ∀ i j : A,
      (S.base.metric (t : Real)).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0) :
    HasDerivAt (fun r => hamiltonKField S r x)
      (hamiltonKTimeDerivativeAt S t x basis) (t : Real) := by
  rw [hasDerivAt_iff_hasFDerivAt, ← hasFDerivWithinAt_univ,
    ← hasDerivWithinAt_iff_hasFDerivWithinAt]
  apply tensor0S_hasDerivWithinAt_of_components basis
  intro slots
  let rmSlots := fun q : Fin 4 => slots (curvatureSlotSwap q)
  have hbase := rm04Base_of_solution_any
    (I := I) S hS t x basis horth rmSlots
  have hbaseAt := hbase.hasDerivAt (D.regular_mem_nhds t.2)
  simpa only [component0S, hamiltonKTimeDerivativeAt, hamiltonKField, Tensor0SField.domDomCongr_apply,
    Tensor0SSpace.domDomCongr_apply,
    coordEquiv0S_symm_apply, rmSlots] using hbaseAt.hasDerivWithinAt (s := Set.univ)

theorem HamiltonHarnack.hamiltonPField_hasDerivAt
    [I.Boundaryless]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (t : RealTimeInterval.RegularTime D) (x : M) :
    HasDerivAt (fun r => hamiltonPField (S.base.metric r) x)
        (deriv (fun r => hamiltonPField (S.base.metric r) x) t) (t : Real) := by
  have h : DifferentiableAt ℝ (fun r => hamiltonPField (S.base.metric r) x) (t : ℝ) := by
    apply tensor0S_differentiableAt_of_components (coordinateFrameAtToBasis (I := I) x)
    intro m
    exact ((hamiltonPAt_hasDerivWithinAt_of_ricci_flow S hS t x
      (fun q => coordinateFrameAtToBasis (I := I) x (m q))).hasDerivAt
        (D.regular_mem_nhds t.2)).differentiableAt
  exact h.hasFDerivAt.hasDerivAt

theorem HamiltonHarnack.hamiltonMOriginField_hasDerivAt
    [I.Boundaryless]
    {D : RealTimeInterval} {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (clock : HarnackClock) (ht : clock.time ∈ D.regular)
    (x : M) (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      (S.base.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0) :
    HasDerivAt (fun s => hamiltonMOriginField clock.origin s (S.base.metric s) x)
      (deriv (fun s => hamiltonMOriginField clock.origin s (S.base.metric s) x)
        clock.time) clock.time := by
  let T := fun s => tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x
    (hamiltonMOriginField clock.origin s (S.base.metric s) x)
  let R := (ricciEndAt (S.base.metric clock.time)
    (metricRicci (S.base.metric clock.time) x)).toContinuousLinearMap
  let A := fun s : ℝ => ContinuousLinearMap.id ℝ (TangentSpace I x) + (s - clock.time) • R
  have hA : DifferentiableAt ℝ A clock.time := by
    dsimp only [A]
    fun_prop
  have hTA := ContinuousMultilinearMap.differentiableAt_of_basis_eval basis
    (f := fun s => (T s).compContinuousLinearMap (fun _ => A s)) (x := clock.time)
    (fun m => by
      have hm := (hamiltonMOriginField_hasDerivWithinAt_moving S hS clock ht x basis
        horth (m 0) (m 1)).hasDerivAt (D.regular_mem_nhds ht)
      convert hm.differentiableAt using 1
      funext s
      change hamiltonMOriginField clock.origin s (S.base.metric s) x
        (fun q => A s (basis (m q))) = _
      have hslots : (fun q => A s (basis (m q))) =
          vec2 (oneTimeUhlenbeckVector (S.base.metric clock.time) clock.time s (basis (m 0)))
            (oneTimeUhlenbeckVector (S.base.metric clock.time) clock.time s (basis (m 1))) := by
        funext q
        fin_cases q <;> rfl
      rw [hslots])
  have hT := ContinuousMultilinearMap.differentiableAt_of_compContinuousLinearMap
    (ContinuousLinearEquiv.refl ℝ (TangentSpace I x)) (by simp [A]) hA hTA
  let e := (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x).symm.toContinuousLinearMap
  have h := e.hasFDerivAt.comp clock.time hT.hasFDerivAt
  exact h.differentiableAt.hasFDerivAt.hasDerivAt

omit [CompleteSpace E] [T2Space M] in
private theorem ricciEnd_repr_orthonormal_matrix
    {x : M} {Idx : Type*} [Finite Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (Ric : Tensor02At (I := I) (M := M) x) (i p : Idx) :
    basis.repr (ricciEndAt (I := I) g Ric (basis i)) p =
      Ric (vec2 (I := I) (basis i) (basis p)) := by
  classical
  let _ := Fintype.ofFinite Idx
  have hinv := metricInverseInBasis_of_orthonormal (I := I) g basis horth
  rw [basis_repr_eq_sum_inv_inner (I := I) g x basis
    (fun i j => if i = j then (1 : Real) else 0) hinv]
  simp only [ricciEnd_inner, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem HamiltonHarnack.hamiltonK_fixedHeat_component
    {D : RealTimeInterval} {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (t : RealTimeInterval.RegularTime D) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      (S.base.metric (t : Real)).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (hRm : Rm04Symm (fun a b c d =>
      S.base.rm04 (t : Real) x
        (vec4 (I := I) (basis a) (basis b) (basis c) (basis d))))
    (hTrace : curvatureRicciTraceComponents
      (fun a b c d => S.base.rm04 (t : Real) x
        (vec4 (I := I) (basis a) (basis b) (basis c) (basis d)))
      (fun a b => metricRicci (I := I) (M := M)
        (S.base.metric (t : Real)) x
          (vec2 (I := I) (basis a) (basis b)))) :
    let Kdot := hamiltonKTimeDerivativeAt S t x basis
    let nabla2K := Tensor0SField.domDomCongr ∞
      (frontExtendEquiv (frontExtendEquiv curvatureSlotSwap))
      (nablaKRm04Field (I := I) S (t : Real) 2)
    let roughK := metricTrace0S2TensorInBasis (I := I) basis
      (identityInvMetric (Idx := Fin n)) (nabla2K x)
    let Ric := metricRicci (I := I) (M := M)
      (S.base.metric (t : Real)) x
    let RicEnd := (ricciEndAt (I := I) (S.base.metric (t : Real)) Ric).toContinuousLinearMap
    ∀ a b c d,
      (Kdot - roughK + covariantEndomorphismAction0S (I := I)
          (hamiltonKField (I := I) S (t : Real) x) RicEnd)
          (vec4 (I := I) (basis a) (basis b) (basis c) (basis d)) =
        hamiltonRmReactionComponent
          (fun i j k l => S.base.rm04 (t : Real) x
            (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
          a b d c := by
  classical
  dsimp only
  intro a b c d
  let R := fun i j k l => S.base.rm04 (t : Real) x
    (vec4 (I := I) (basis i) (basis j) (basis k) (basis l))
  let Ric := metricRicci (I := I) (M := M)
    (S.base.metric (t : Real)) x
  let RicComp := fun i j => Ric (vec2 (I := I) (basis i) (basis j))
  let RicEnd := (ricciEndAt (I := I) (S.base.metric (t : Real)) Ric).toContinuousLinearMap
  let slots : Fin 4 -> Fin n := ![a, b, c, d]
  let rmSlots : Fin 4 -> Fin n := ![a, b, d, c]
  have hslots : (fun i => basis (slots i)) =
      vec4 (I := I) (basis a) (basis b) (basis c) (basis d) := by
    funext i
    fin_cases i <;> rfl
  have hrmSlots : (fun i => basis (rmSlots i)) =
      vec4 (I := I) (basis a) (basis b) (basis d) (basis c) := by
    funext i
    fin_cases i <;> rfl
  have hswapSlots : (fun q : Fin 4 => slots (curvatureSlotSwap q)) = rmSlots := by
    funext q
    fin_cases q <;> rfl
  have hRfun :
      (fun q : Fin 4 -> Fin n =>
        S.base.rm04 (t : Real) x (fun p => basis (q p))) =
        fun q => R (q 0) (q 1) (q 2) (q 3) := by
    funext q
    apply congrArg (S.base.rm04 (t : Real) x)
    funext p
    fin_cases p <;> rfl
  have hrough :
      metricTrace0S2TensorInBasis (I := I) basis
          (identityInvMetric (Idx := Fin n))
          ((Tensor0SField.domDomCongr ∞
            (frontExtendEquiv (frontExtendEquiv curvatureSlotSwap))
            (nablaKRm04Field (I := I) S (t : Real) 2)) x)
          (fun i => basis (slots i)) =
        tensor0SComponent (I := I)
          (metricTrace0S2TensorInBasis (I := I) basis
            (identityInvMetric (Idx := Fin n))
            (nablaKRm04Field (I := I) S (t : Real) 2 x))
          (fun i => basis i) rmSlots := by
    rw [metricTrace0S2TensorInBasis_apply]
    rw [tensor0SComponent_apply, metricTrace0S2TensorInBasis_apply]
    unfold metricTrace0S2InBasis
    simp only [Tensor0SField.domDomCongr_apply,
      Tensor0SSpace.domDomCongr_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    apply congrArg (nablaKRm04Field (I := I) S (t : Real) 2 x)
    funext q
    fin_cases q <;> rfl
  have haction :
      covariantEndomorphismAction0S (I := I)
          (hamiltonKField (I := I) S (t : Real) x) RicEnd
          (fun i => basis (slots i)) =
        (∑ p, RicComp a p * R p b d c) +
        (∑ p, RicComp b p * R a p d c) +
        (∑ p, RicComp c p * R a b d p) +
        (∑ p, RicComp d p * R a b p c) := by
    change tensor0SComponent (I := I)
        (covariantEndomorphismAction0S (I := I)
          (hamiltonKField (I := I) S (t : Real) x) RicEnd) basis slots = _
    rw [tensor0SComponent_covariantEndomorphismAction0S]
    unfold covariantEndomorphismActionArray
    rw [Fin.sum_univ_four]
    simp only [RicEnd, LinearMap.coe_toContinuousLinearMap']
    simp_rw [ricciEnd_repr_orthonormal_matrix
      (I := I) (S.base.metric (t : Real)) basis horth Ric]
    simp only [hamiltonKField, Tensor0SField.domDomCongr_apply,
      Tensor0SSpace.domDomCongr_apply, tensor0SComponent_apply,
      Function.update_apply, slots, R, RicComp]
    congr 1
  rw [← hslots]
  rw [Tensor0SSpace.add_apply, Tensor0SSpace.sub_apply,
    hamiltonKTimeDerivativeAt, coordEquiv0S_symm_apply, hrough, haction]
  rw [hswapSlots, hRfun]
  change _ = hamiltonRmReactionComponent R a b d c
  have hreaction := hamiltonRmReact_add_ricci_slot_actions
    R RicComp hRm hTrace a b d c
  change _ = hamiltonRmReactionComponent R a b d c at hreaction
  linear_combination hreaction

theorem HamiltonHarnack.hamiltonM_fixedHeat_component
    [I.Boundaryless]
    {D : RealTimeInterval} {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (clock : HarnackClock) (ht : clock.time ∈ D.regular)
    (x : M) (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      (S.base.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (a b : Fin n) :
    let Mdot := deriv (fun s => hamiltonMOriginField clock.origin s (S.base.metric s) x)
      clock.time
    let derivs := CanonicalSpatialDerivs0S.ofSmoothConnection
      (metricCov (I := I) (M := M) (S.base.metric clock.time))
      (metricCov_smooth (I := I) (M := M) (S.base.metric clock.time))
      (hamiltonMOriginField (I := I) clock.origin clock.time
        (S.base.metric clock.time))
    let Ric := metricRicci (I := I) (M := M)
      (S.base.metric clock.time) x
    let RicEnd := (ricciEndAt (I := I)
      (S.base.metric clock.time) Ric).toContinuousLinearMap
    (Mdot - metricTrace0S2TensorInBasis (I := I) basis
        (identityInvMetric (Idx := Fin n)) (derivs.nabla2A x) +
        covariantEndomorphismAction0S (I := I)
          (hamiltonMOriginField (I := I) clock.origin clock.time
            (S.base.metric clock.time) x) RicEnd)
        (vec2 (I := I) (basis a) (basis b)) =
      hamiltonMEvolutionReactionComponent clock
        (fun i j k l => S.base.rm04 clock.time x
          (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
        (fun i j => Ric (vec2 (I := I) (basis i) (basis j)))
        (fun i j k => metricNablaRic (I := I) (M := M)
          (S.base.metric clock.time) x
          (vec3 (I := I) (basis i) (basis j) (basis k)))
        (fun i j k l => hamiltonNablaPField
          (I := I) (S.base.metric clock.time) x
          (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
        (fun i j => hamiltonDivPAt
          (I := I) (S.base.metric clock.time) x
          (vec2 (I := I) (basis i) (basis j))) a b := by
  classical
  dsimp only
  let g := S.base.metric clock.time
  let Ric := metricRicci (I := I) (M := M) g x
  let RicEnd := (ricciEndAt (I := I) g Ric).toContinuousLinearMap
  let v := vec2 (basis a) (basis b)
  have hslot (i : Fin 2) : HasDerivAt
      (fun s => oneTimeUhlenbeckVector g clock.time s (v i)) (RicEnd (v i)) clock.time := by
    convert (hasDerivAt_const clock.time (v i)).add
      (((hasDerivAt_id clock.time).sub_const clock.time).smul_const (RicEnd (v i))) using 1 <;>
      (try simp only [zero_add, one_smul]); rfl
  have hT := hamiltonMOriginField_hasDerivAt S hS clock ht x basis horth
  have hjet := tensor0S_apply_hasDerivAt hT hslot
  have hvec (s : ℝ) : (fun i => oneTimeUhlenbeckVector g clock.time s (v i)) =
      vec2 (oneTimeUhlenbeckVector g clock.time s (basis a))
        (oneTimeUhlenbeckVector g clock.time s (basis b)) := by
    funext i
    fin_cases i <;> rfl
  have hm := (hamiltonMOriginField_hasDerivWithinAt_moving S hS clock ht x basis horth a b).hasDerivAt
    (D.regular_mem_nhds ht)
  simp only [hvec] at hjet
  have heq := hjet.unique hm
  simp only [oneTimeUhlenbeckVector, sub_self, zero_smul, add_zero, HarnackClock.elapsed] at heq
  have hrough := hamiltonMOriginField_rough_laplacian_component
    (I := I) clock.origin clock.time g x basis horth a b
  dsimp only at hrough
  rw [Tensor0SSpace.add_apply, Tensor0SSpace.sub_apply, hrough,
    covariantEndomorphismAction0S_apply]
  exact (show ∀ d l r e : ℝ, d + r = l + e → d - l + r = e by
    intro d l r e h
    linarith only [h]) _ _ _ _ heq

end DifferentialGeometry.PDE.RicciFlow
