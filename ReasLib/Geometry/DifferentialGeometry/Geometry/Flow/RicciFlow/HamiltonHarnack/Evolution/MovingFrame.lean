/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Evolution.Coordinates
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Evolution.Components
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.PerturbedEvolution

/-! # Differentiation in the Uhlenbeck frame -/

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open HamiltonHarnack

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor.RSTensor
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

noncomputable def oneTimeUhlenbeckVector
    [T2Space M]
    (g : SmoothRiemannianMetric I M) {x : M}
    (t s : Real) (X : TangentSpace I x) : TangentSpace I x :=
  X + (s - t) • ricciEndAt (I := I) g
    (metricRicci (I := I) (M := M) g x) X

omit [FiniteDimensional Real E] in
theorem HamiltonHarnack.tensor02At_affine_correction_hasDerivWithinAt
    {x : M} {D : Set Real} {t : Real}
    (T : Real → Tensor02At (I := I) x)
    (hT : ∀ X Y, ContinuousWithinAt (fun s => T s (vec2 X Y)) D t)
    (A B RA RB : TangentSpace I x) :
    HasDerivWithinAt (fun s => T s (vec2 (A + (s - t) • RA) (B + (s - t) • RB)) -
        T s (vec2 A B)) (T t (vec2 RA B) + T t (vec2 A RB)) D t := by
  have h (v : Fin 2 → TangentSpace I x) : ContinuousWithinAt (fun s => T s v) D t := by
    rw [show v = vec2 (v 0) (v 1) by funext i; fin_cases i <;> rfl]
    exact hT _ _
  have hc := tensor0S_affine_correction_hasDerivWithinAt T h (vec2 A B) (vec2 RA RB)
  rw [Fin.sum_univ_two] at hc
  convert hc using 1
  · funext s
    congr 2
    funext i
    fin_cases i <;> rfl
  · congr 2 <;> funext i <;> fin_cases i <;> rfl

omit [FiniteDimensional Real E] in
private theorem tensor02At_hasDerivWithinAt_affine_slots
    {x : M} {D : Set Real} {t : Real}
    (T : Real → Tensor02At (I := I) (M := M) x)
    (T' : Tensor02At (I := I) (M := M) x)
    (hD : ∀ X Y, HasDerivWithinAt
      (fun s : Real => T s (vec2 X Y))
      (T' (vec2 X Y)) D t)
    (A B RA RB : TangentSpace I x) :
    HasDerivWithinAt
      (fun s : Real => T s
        (vec2 (A + (s - t) • RA) (B + (s - t) • RB)))
      (T' (vec2 A B) +
        T t (vec2 RA B) + T t (vec2 A RB)) D t := by
  have h := tensor02At_affine_correction_hasDerivWithinAt T
    (fun X Y => (hD X Y).continuousWithinAt) A B RA RB
  simpa only [sub_add_cancel, add_assoc, add_comm (_ + _) (T' _)] using!
    h.fun_add (hD A B)

omit [FiniteDimensional Real E] in
theorem HamiltonHarnack.tensor04At_hasDerivWithinAt_affine_slots
    {x : M} {Dset : Set Real} {t : Real}
    (T : Real → Tensor04At (I := I) (M := M) x)
    (T' : Real)
    (A B C D RA RB RC RD : TangentSpace I x)
    (hbase : HasDerivWithinAt
      (fun s : Real => T s (vec4 A B C D)) T' Dset t)
    (hDiff : ∀ X Y Z W, DifferentiableWithinAt Real
      (fun s : Real => T s (vec4 X Y Z W)) Dset t)
    :
    HasDerivWithinAt
      (fun s : Real => T s
        (vec4 (A + (s - t) • RA) (B + (s - t) • RB)
          (C + (s - t) • RC) (D + (s - t) • RD)))
      (T' +
        T t (vec4 RA B C D) +
        T t (vec4 A RB C D) +
        T t (vec4 A B RC D) +
        T t (vec4 A B C RD)) Dset t := by
  have h (v : Fin 4 → TangentSpace I x) : ContinuousWithinAt (fun s => T s v) Dset t := by
    rw [show v = vec4 (v 0) (v 1) (v 2) (v 3) by funext i; fin_cases i <;> rfl]
    exact (hDiff _ _ _ _).continuousWithinAt
  have hc := tensor0S_affine_correction_hasDerivWithinAt T h (vec4 A B C D)
    (vec4 RA RB RC RD)
  have hfull := hc.fun_add hbase
  simp only [sub_add_cancel, Fin.sum_univ_four, add_comm _ T', ← add_assoc] at hfull
  convert hfull using 1
  · funext s
    congr 1
    funext i
    fin_cases i <;> rfl
  · congr 5 <;> funext i <;> fin_cases i <;> rfl

theorem HamiltonHarnack.rm04Base_differentiableWithinAt_of_solution
    [I.Boundaryless] [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric (t : Real)).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (v : Fin 4 -> TangentSpace I x) :
    DifferentiableWithinAt Real
      (fun s : Real => S.base.rm04 s x v) D.carrier (t : Real) := by
  classical
  have hexp :
      (fun s : Real => S.base.rm04 s x v) =
        fun s : Real =>
          ∑ m : Fin 4 -> Fin n,
            S.base.rm04 s x (fun q => basis (m q)) *
              ∏ q : Fin 4, basis.coord (m q) (v q) := by
    funext s
    rw [tensor0S_apply_eq_sum (I := I) basis (S.base.rm04 s x) v]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [component0S_apply]
  rw [hexp]
  refine DifferentiableWithinAt.fun_sum ?_
  intro m _
  exact (rm04Base_of_solution_any (I := I) S hS t x basis horth m).differentiableWithinAt.mul_const _

theorem HamiltonHarnack.hamiltonRmReact_add_ricci_slot_actions
    {Idx : Type*} [Fintype Idx]
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real)
    (hRm : Rm04Symm R)
    (hTrace : curvatureRicciTraceComponents R Ric)
    (a b c d : Idx) :
    DifferentialGeometry.Geometry.Connection.hamiltonRmReact
        (fun q => R (q 0) (q 1) (q 2) (q 3)) ![a, b, c, d] +
        (∑ p : Idx, Ric a p * R p b c d) +
        (∑ p : Idx, Ric b p * R a p c d) +
        (∑ p : Idx, Ric c p * R a b p d) +
        (∑ p : Idx, Ric d p * R a b c p) =
      hamiltonRmReactionComponent R a b c d := by
  classical
  have htrace' (i j : Idx) : (∑ e : Idx, R i e j e) = -Ric i j := by
    calc
      (∑ e : Idx, R i e j e) = ∑ e : Idx, -R e i j e := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [hRm.swap12]
      _ = -(∑ e : Idx, R e i j e) := by rw [Finset.sum_neg_distrib]
      _ = -Ric i j := by rw [hTrace]
  have hslot (i : Idx) (F : Idx -> Real) :
      (∑ e : Idx, ∑ f : Idx, R i e f e * F f) =
        -(∑ f : Idx, Ric i f * F f) := by
    calc
      (∑ e : Idx, ∑ f : Idx, R i e f e * F f) =
          ∑ f : Idx, ∑ e : Idx, R i e f e * F f := Finset.sum_comm
      _ = ∑ f : Idx, (∑ e : Idx, R i e f e) * F f := by
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_mul]
      _ = -(∑ f : Idx, Ric i f * F f) := by
        simp only [htrace', neg_mul, Finset.sum_neg_distrib]
  unfold DifferentialGeometry.Geometry.Connection.hamiltonRmReact
    hamiltonRmReactionComponent hamiltonBComponent
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, neg_mul, sub_neg_eq_add]
  rw [hslot a (fun f => R f b c d), hslot b (fun f => R a f c d),
    hslot c (fun f => R a b f d), hslot d (fun f => R a b c f)]
  ring

theorem HamiltonHarnack.inverse_metric_double_trace_drift
    {Idx : Type*} [Fintype Idx]
    (R : Idx -> Idx -> Idx -> Idx -> Real)
    (Ric : Idx -> Idx -> Real)
    (hRic : forall i j, Ric i j = Ric j i)
    (a b : Idx) :
    2 * (∑ i : Idx, ∑ j : Idx, ∑ k : Idx,
        Ric i j * R a k i b * Ric k j) +
      2 * (∑ i : Idx, ∑ k : Idx, ∑ l : Idx,
        Ric k l * R a k i b * Ric l i) =
      ∑ c : Idx, ∑ d : Idx,
        (((∑ p : Idx, Ric c p * R a p d b) +
              ∑ p : Idx, Ric d p * R a c p b) * Ric c d +
          R a c d b *
            ((∑ p : Idx, Ric c p * Ric p d) +
              ∑ p : Idx, Ric d p * Ric c p)) := by
  classical
  have hRmSecond :
      (∑ i : Idx, ∑ k : Idx, ∑ l : Idx,
          Ric k l * R a k i b * Ric l i) =
        ∑ c : Idx, ∑ d : Idx, ∑ p : Idx,
          (Ric c p * R a p d b) * Ric c d := by
    calc
      (∑ i : Idx, ∑ k : Idx, ∑ l : Idx,
          Ric k l * R a k i b * Ric l i) =
        ∑ i : Idx, ∑ l : Idx, ∑ k : Idx,
          Ric k l * R a k i b * Ric l i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
      _ = ∑ l : Idx, ∑ i : Idx, ∑ k : Idx,
          Ric k l * R a k i b * Ric l i := Finset.sum_comm
      _ = ∑ c : Idx, ∑ d : Idx, ∑ p : Idx,
          (Ric c p * R a p d b) * Ric c d := by
            refine Finset.sum_congr rfl fun c _ => ?_
            refine Finset.sum_congr rfl fun d _ => ?_
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [hRic p c]
  have hRmThird :
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx,
          Ric i j * R a k i b * Ric k j) =
        ∑ c : Idx, ∑ d : Idx, ∑ p : Idx,
          (Ric d p * R a c p b) * Ric c d := by
    calc
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx,
          Ric i j * R a k i b * Ric k j) =
        ∑ i : Idx, ∑ k : Idx, ∑ j : Idx,
          Ric i j * R a k i b * Ric k j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
      _ = ∑ k : Idx, ∑ i : Idx, ∑ j : Idx,
          Ric i j * R a k i b * Ric k j := Finset.sum_comm
      _ = ∑ k : Idx, ∑ j : Idx, ∑ i : Idx,
          Ric i j * R a k i b * Ric k j := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm]
      _ = ∑ c : Idx, ∑ d : Idx, ∑ p : Idx,
          (Ric d p * R a c p b) * Ric c d := by
            refine Finset.sum_congr rfl fun c _ => ?_
            refine Finset.sum_congr rfl fun d _ => ?_
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [hRic d p]
  have hRicFirst :
      (∑ i : Idx, ∑ k : Idx, ∑ l : Idx,
          Ric k l * R a k i b * Ric l i) =
        ∑ c : Idx, ∑ d : Idx, ∑ p : Idx,
          R a c d b * (Ric c p * Ric p d) := by
    calc
      (∑ i : Idx, ∑ k : Idx, ∑ l : Idx,
          Ric k l * R a k i b * Ric l i) =
        ∑ k : Idx, ∑ i : Idx, ∑ l : Idx,
          Ric k l * R a k i b * Ric l i := Finset.sum_comm
      _ = ∑ c : Idx, ∑ d : Idx, ∑ p : Idx,
          R a c d b * (Ric c p * Ric p d) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            refine Finset.sum_congr rfl fun d _ => ?_
            refine Finset.sum_congr rfl fun p _ => ?_
            ring
  have hRicSecond :
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx,
          Ric i j * R a k i b * Ric k j) =
        ∑ c : Idx, ∑ d : Idx, ∑ p : Idx,
          R a c d b * (Ric d p * Ric c p) := by
    calc
      (∑ i : Idx, ∑ j : Idx, ∑ k : Idx,
          Ric i j * R a k i b * Ric k j) =
        ∑ i : Idx, ∑ k : Idx, ∑ j : Idx,
          Ric i j * R a k i b * Ric k j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
      _ = ∑ k : Idx, ∑ i : Idx, ∑ j : Idx,
          Ric i j * R a k i b * Ric k j := Finset.sum_comm
      _ = ∑ c : Idx, ∑ d : Idx, ∑ p : Idx,
          R a c d b * (Ric d p * Ric c p) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            refine Finset.sum_congr rfl fun d _ => ?_
            refine Finset.sum_congr rfl fun p _ => ?_
            ring
  symm
  calc
    (∑ c : Idx, ∑ d : Idx,
        (((∑ p : Idx, Ric c p * R a p d b) +
              ∑ p : Idx, Ric d p * R a c p b) * Ric c d +
          R a c d b *
            ((∑ p : Idx, Ric c p * Ric p d) +
              ∑ p : Idx, Ric d p * Ric c p))) =
      (∑ c : Idx, ∑ d : Idx, ∑ p : Idx,
          (Ric c p * R a p d b) * Ric c d) +
        (∑ c : Idx, ∑ d : Idx, ∑ p : Idx,
          (Ric d p * R a c p b) * Ric c d) +
        (∑ c : Idx, ∑ d : Idx, ∑ p : Idx,
          R a c d b * (Ric c p * Ric p d)) +
        ∑ c : Idx, ∑ d : Idx, ∑ p : Idx,
          R a c d b * (Ric d p * Ric c p) := by
            simp only [add_mul, mul_add, Finset.sum_add_distrib,
              Finset.sum_mul, Finset.mul_sum]
            ring
    _ =
      (∑ i : Idx, ∑ k : Idx, ∑ l : Idx,
          Ric k l * R a k i b * Ric l i) +
        (∑ i : Idx, ∑ j : Idx, ∑ k : Idx,
          Ric i j * R a k i b * Ric k j) +
        (∑ i : Idx, ∑ k : Idx, ∑ l : Idx,
          Ric k l * R a k i b * Ric l i) +
        ∑ i : Idx, ∑ j : Idx, ∑ k : Idx,
          Ric i j * R a k i b * Ric k j := by
            rw [← hRmSecond, ← hRmThird, ← hRicFirst, ← hRicSecond]
    _ =
      2 * (∑ i : Idx, ∑ j : Idx, ∑ k : Idx,
          Ric i j * R a k i b * Ric k j) +
        2 * (∑ i : Idx, ∑ k : Idx, ∑ l : Idx,
          Ric k l * R a k i b * Ric l i) := by ring

theorem HamiltonHarnack.tensor04At_apply_ricciEnd_slot_orthonormal
    {x : M} {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : forall i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (Ric : Tensor02At (I := I) (M := M) x)
    (T : Tensor04At (I := I) (M := M) x)
    (slots : Fin 4 -> Idx) (r : Fin 4) :
    T (Function.update (fun i => basis (slots i)) r
        (ricciEndAt (I := I) g Ric (basis (slots r)))) =
      ∑ p : Idx,
        Ric (vec2 (I := I) (basis (slots r)) (basis p)) *
          T (Function.update (fun i => basis (slots i)) r (basis p)) := by
  have hinv := metricInverseInBasis_of_orthonormal (I := I) g basis horth
  have hrepr (p : Idx) :
      basis.repr (ricciEndAt (I := I) g Ric (basis (slots r))) p =
        Ric (vec2 (I := I) (basis (slots r)) (basis p)) := by
    rw [basis_repr_eq_sum_inv_inner (I := I) g x basis
      (fun i j => if i = j then (1 : Real) else 0) hinv]
    simp only [ricciEnd_inner, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hend :
      ricciEndAt (I := I) g Ric (basis (slots r)) =
        ∑ p : Idx,
          basis.repr (ricciEndAt (I := I) g Ric (basis (slots r))) p • basis p :=
    (basis.sum_repr (ricciEndAt (I := I) g Ric (basis (slots r)))).symm
  rw [hend]
  change T.toMultilinearMap
      (Function.update (fun i => basis (slots i)) r
        (∑ p : Idx,
          basis.repr (ricciEndAt (I := I) g Ric (basis (slots r))) p • basis p)) = _
  rw [MultilinearMap.map_update_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [MultilinearMap.map_update_smul, hrepr, smul_eq_mul]
  rfl

noncomputable def HamiltonHarnack.hamiltonRmRoughLaplacianField
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4 :=
  metricTraceFirstTwoField (I := I) (M := M) (S.base.metric t)
    (nablaKRm04Field (I := I) S t 2)

theorem HamiltonHarnack.hamiltonRmRoughLaplacianField_apply_orthonormal
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) {x : M}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric t).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (a b c d : Fin n) :
    hamiltonRmRoughLaplacianField (I := I) S t x
        (vec4 (I := I) (basis a) (basis b) (basis c) (basis d)) =
      ∑ e : Fin n, nablaKRm04Field (I := I) S t 2 x
        (vec6 (I := I) (basis e) (basis e)
          (basis a) (basis b) (basis c) (basis d)) := by
  rw [hamiltonRmRoughLaplacianField,
    metricTraceFirstTwoField_apply_orthonormal
      (I := I) (S.base.metric t) basis horth]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  funext q
  fin_cases q <;> rfl

theorem HamiltonHarnack.hamiltonRmRoughLaplacianField_eq_component_orthonormal
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) {x : M}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric t).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (m : Fin 4 -> Fin n) :
    tensor0SComponent (I := I)
        (metricTrace0S2TensorInBasis (I := I) basis
          (identityInvMetric (Idx := Fin n))
          (nablaKRm04Field (I := I) S t 2 x))
        (fun i => basis i) m =
      hamiltonRmRoughLaplacianField (I := I) S t x
        (fun q => basis (m q)) := by
  rw [tensor0SComponent_apply, metricTrace0S2TensorInBasis_apply,
    hamiltonRmRoughLaplacianField,
    metricTraceFirstTwoField_apply_orthonormal
      (I := I) (S.base.metric t) basis horth]
  unfold metricTrace0S2InBasis identityInvMetric diagonalInvMetric
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

private theorem hamiltonNablaPTimeVariationField_apply_orthonormal
    [T2Space M]
    {n : Nat}
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (d a b c : Fin n) :
    hamiltonNablaPTimeVariationField (I := I) g x
        (vec4 (I := I) (basis d) (basis a) (basis b) (basis c)) =
      hamiltonNablaPTimeDerivativeField (I := I) g x
          (vec4 (I := I) (basis d) (basis a) (basis b) (basis c)) -
        (∑ p : Fin n,
          ricciFlowConnectionVariationField (I := I) g x
              (vec3 (I := I) (basis d) (basis a) (basis p)) *
            hamiltonPField (I := I) g x
              (vec3 (I := I) (basis p) (basis b) (basis c))) -
        (∑ p : Fin n,
          ricciFlowConnectionVariationField (I := I) g x
              (vec3 (I := I) (basis d) (basis b) (basis p)) *
            hamiltonPField (I := I) g x
              (vec3 (I := I) (basis a) (basis p) (basis c))) -
        ∑ p : Fin n,
          ricciFlowConnectionVariationField (I := I) g x
              (vec3 (I := I) (basis d) (basis c) (basis p)) *
            hamiltonPField (I := I) g x
              (vec3 (I := I) (basis a) (basis b) (basis p)) := by
  classical
  have hinv := metricInverseInBasis_of_orthonormal (I := I) g basis horth
  rw [hamiltonNablaPTimeVariationField]
  simp only [ContMDiffSection.coe_sub, Pi.sub_apply, Tensor0SSpace.sub_apply]
  rw [connectionVariationPFirstField_apply_basis
      (I := I) g basis (fun i j => if i = j then (1 : Real) else 0) hinv,
    connectionVariationPSecondField_apply_basis
      (I := I) g basis (fun i j => if i = j then (1 : Real) else 0) hinv,
    connectionVariationPThirdField_apply_basis
      (I := I) g basis (fun i j => if i = j then (1 : Real) else 0) hinv]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

private theorem hamiltonDivPTimeDerivativeField_apply_orthonormal
    [T2Space M]
    {n : Nat}
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (a b : Fin n) :
    hamiltonDivPTimeDerivativeField (I := I) g x
        (vec2 (I := I) (basis a) (basis b)) =
      (∑ c : Fin n,
        hamiltonNablaPTimeVariationField (I := I) g x
          (vec4 (I := I) (basis c) (basis c) (basis a) (basis b))) +
        2 * ∑ c : Fin n, ∑ p : Fin n,
          metricRicci (I := I) (M := M) g x
              (vec2 (I := I) (basis c) (basis p)) *
            hamiltonNablaPField (I := I) g x
              (vec4 (I := I) (basis c) (basis p) (basis a) (basis b)) := by
  classical
  have hinv := metricInverseInBasis_of_orthonormal (I := I) g basis horth
  rw [hamiltonDivPTimeDerivativeField_apply_basis
    (I := I) g basis (fun i j => if i = j then (1 : Real) else 0) hinv]
  have htrace := ricciNablaPTraceField_apply_basis
    (I := I) g basis (fun i j => if i = j then (1 : Real) else 0) hinv
      (basis a) (basis b)
  rw [htrace]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]

private theorem uhlenbeck_time_derivative_trace_expand
    {Idx : Type*} [Fintype Idx]
    (Ric : Idx -> Idx -> Real)
    (nablaRic : Idx -> Idx -> Idx -> Real)
    (P : Idx -> Idx -> Idx -> Real)
    (NP NPt : Idx -> Idx -> Idx -> Idx -> Real)
    (hRic : forall i j, Ric i j = Ric j i)
    (a b : Idx) :
    (∑ c : Idx,
      uhlenbeckTimeDerivativeOfCovariantDerivative Ric nablaRic
        (fun slots : Fin 3 -> Idx => P (slots 0) (slots 1) (slots 2))
        (fun d slots => NP d (slots 0) (slots 1) (slots 2))
        (fun d slots => NPt d (slots 0) (slots 1) (slots 2)) c
        (fun r : Fin 3 => if r = 0 then c else if r = 1 then a else b)) =
      (∑ c : Idx,
        (NPt c c a b -
          (∑ p : Idx,
            ricciFlowConnectionVariationOrthonormal nablaRic c c p * P p a b) -
          (∑ p : Idx,
            ricciFlowConnectionVariationOrthonormal nablaRic c a p * P c p b) -
          (∑ p : Idx,
            ricciFlowConnectionVariationOrthonormal nablaRic c b p * P c a p))) +
        2 * (∑ c : Idx, ∑ p : Idx, Ric c p * NP c p a b) +
        (∑ p : Idx, Ric a p * (∑ c : Idx, NP c c p b)) +
        ∑ p : Idx, Ric b p * (∑ c : Idx, NP c c a p) := by
  classical
  have htrace :
      (∑ c : Idx, ∑ p : Idx, Ric c p * NP p c a b) =
        ∑ c : Idx, ∑ p : Idx, Ric c p * NP c p a b := by
    calc
      (∑ c : Idx, ∑ p : Idx, Ric c p * NP p c a b) =
          ∑ p : Idx, ∑ c : Idx, Ric c p * NP p c a b :=
        Finset.sum_comm
      _ = ∑ c : Idx, ∑ p : Idx, Ric c p * NP c p a b := by
        refine Finset.sum_congr rfl fun c _ => ?_
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hRic p c]
  have houtA :
      (∑ c : Idx, ∑ p : Idx, Ric a p * NP c c p b) =
        ∑ p : Idx, Ric a p * (∑ c : Idx, NP c c p b) := by
    calc
      (∑ c : Idx, ∑ p : Idx, Ric a p * NP c c p b) =
          ∑ p : Idx, ∑ c : Idx, Ric a p * NP c c p b :=
        Finset.sum_comm
      _ = ∑ p : Idx, Ric a p * (∑ c : Idx, NP c c p b) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
  have houtB :
      (∑ c : Idx, ∑ p : Idx, Ric b p * NP c c a p) =
        ∑ p : Idx, Ric b p * (∑ c : Idx, NP c c a p) := by
    calc
      (∑ c : Idx, ∑ p : Idx, Ric b p * NP c c a p) =
          ∑ p : Idx, ∑ c : Idx, Ric b p * NP c c a p :=
        Finset.sum_comm
      _ = ∑ p : Idx, Ric b p * (∑ c : Idx, NP c c a p) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
  simp only [uhlenbeckTimeDerivativeOfCovariantDerivative,
    covariantTensorRicciSlotAction, Fin.sum_univ_three, Function.update_apply]
  simp only [↓reduceIte, Fin.isValue, one_ne_zero, Fin.reduceEq,
    zero_ne_one, Finset.sum_sub_distrib]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [htrace, houtA, houtB]
  ring

theorem HamiltonHarnack.tensor02At_apply_ricciEnd_first_orthonormal
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : forall i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (Ric : Tensor02At (I := I) (M := M) x)
    (T : Tensor02At (I := I) (M := M) x)
    (a b : Idx) :
    T (vec2 (I := I) (ricciEndAt (I := I) g Ric (basis a)) (basis b)) =
      ∑ p : Idx, Ric (vec2 (I := I) (basis a) (basis p)) *
        T (vec2 (I := I) (basis p) (basis b)) := by
  classical
  have hinv := metricInverseInBasis_of_orthonormal (I := I) g basis horth
  have hrepr (p : Idx) :
      basis.repr (ricciEndAt (I := I) g Ric (basis a)) p =
        Ric (vec2 (I := I) (basis a) (basis p)) := by
    rw [basis_repr_eq_sum_inv_inner (I := I) g x basis
      (fun i j => if i = j then (1 : Real) else 0) hinv]
    simp only [ricciEnd_inner, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hend :
      ricciEndAt (I := I) g Ric (basis a) =
        ∑ p : Idx,
          basis.repr (ricciEndAt (I := I) g Ric (basis a)) p • basis p :=
    (basis.sum_repr (ricciEndAt (I := I) g Ric (basis a))).symm
  rw [hend]
  let slots : Fin 2 -> TangentSpace I x := vec2 (I := I) 0 (basis b)
  have hvec :
      vec2 (I := I)
          (∑ p : Idx,
            basis.repr (ricciEndAt (I := I) g Ric (basis a)) p • basis p)
          (basis b) =
        Function.update slots (0 : Fin 2)
          (∑ p : Idx,
            basis.repr (ricciEndAt (I := I) g Ric (basis a)) p • basis p) := by
    funext q
    fin_cases q <;> simp [slots, vec2, Function.update]
  rw [hvec]
  change T.toMultilinearMap
      (Function.update slots (0 : Fin 2)
        (∑ p : Idx,
          basis.repr (ricciEndAt (I := I) g Ric (basis a)) p • basis p)) = _
  rw [MultilinearMap.map_update_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [MultilinearMap.map_update_smul, hrepr]
  change Ric (vec2 (I := I) (basis a) (basis p)) *
      T (Function.update slots (0 : Fin 2) (basis p)) =
    Ric (vec2 (I := I) (basis a) (basis p)) *
      T (vec2 (I := I) (basis p) (basis b))
  congr 1
  apply congrArg T
  funext q
  fin_cases q <;> simp [slots, vec2, Function.update]

theorem HamiltonHarnack.tensor02At_apply_ricciEnd_second_orthonormal
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : forall i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (Ric : Tensor02At (I := I) (M := M) x)
    (T : Tensor02At (I := I) (M := M) x)
    (a b : Idx) :
    T (vec2 (I := I) (basis a) (ricciEndAt (I := I) g Ric (basis b))) =
      ∑ p : Idx, Ric (vec2 (I := I) (basis b) (basis p)) *
        T (vec2 (I := I) (basis a) (basis p)) := by
  classical
  have hinv := metricInverseInBasis_of_orthonormal (I := I) g basis horth
  have hrepr (p : Idx) :
      basis.repr (ricciEndAt (I := I) g Ric (basis b)) p =
        Ric (vec2 (I := I) (basis b) (basis p)) := by
    rw [basis_repr_eq_sum_inv_inner (I := I) g x basis
      (fun i j => if i = j then (1 : Real) else 0) hinv]
    simp only [ricciEnd_inner, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hend :
      ricciEndAt (I := I) g Ric (basis b) =
        ∑ p : Idx,
          basis.repr (ricciEndAt (I := I) g Ric (basis b)) p • basis p :=
    (basis.sum_repr (ricciEndAt (I := I) g Ric (basis b))).symm
  rw [hend]
  let slots : Fin 2 -> TangentSpace I x := vec2 (I := I) (basis a) 0
  have hvec :
      vec2 (I := I) (basis a)
          (∑ p : Idx,
            basis.repr (ricciEndAt (I := I) g Ric (basis b)) p • basis p) =
        Function.update slots (1 : Fin 2)
          (∑ p : Idx,
            basis.repr (ricciEndAt (I := I) g Ric (basis b)) p • basis p) := by
    funext q
    fin_cases q <;> simp [slots, vec2, Function.update]
  rw [hvec]
  change T.toMultilinearMap
      (Function.update slots (1 : Fin 2)
        (∑ p : Idx,
          basis.repr (ricciEndAt (I := I) g Ric (basis b)) p • basis p)) = _
  rw [MultilinearMap.map_update_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [MultilinearMap.map_update_smul, hrepr]
  change Ric (vec2 (I := I) (basis b) (basis p)) *
      T (Function.update slots (1 : Fin 2) (basis p)) =
    Ric (vec2 (I := I) (basis b) (basis p)) *
      T (vec2 (I := I) (basis a) (basis p))
  congr 1
  apply congrArg T
  funext q
  fin_cases q <;> simp [slots, vec2, Function.update]

private theorem hamiltonDivPTimeDerivativeField_apply_orthonormal_expanded
    [T2Space M]
    {n : Nat}
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (a b : Fin n) :
    hamiltonDivPTimeDerivativeField (I := I) g x
        (vec2 (I := I) (basis a) (basis b)) =
      (∑ c : Fin n,
        (hamiltonNablaPTimeDerivativeField (I := I) g x
              (vec4 (I := I) (basis c) (basis c) (basis a) (basis b)) -
          (∑ p : Fin n,
            ricciFlowConnectionVariationOrthonormal
                (fun i j k => metricNablaRic (I := I) (M := M) g x
                  (vec3 (I := I) (basis i) (basis j) (basis k))) c c p *
              hamiltonPField (I := I) g x
                (vec3 (I := I) (basis p) (basis a) (basis b))) -
          (∑ p : Fin n,
            ricciFlowConnectionVariationOrthonormal
                (fun i j k => metricNablaRic (I := I) (M := M) g x
                  (vec3 (I := I) (basis i) (basis j) (basis k))) c a p *
              hamiltonPField (I := I) g x
                (vec3 (I := I) (basis c) (basis p) (basis b))) -
          (∑ p : Fin n,
            ricciFlowConnectionVariationOrthonormal
                (fun i j k => metricNablaRic (I := I) (M := M) g x
                  (vec3 (I := I) (basis i) (basis j) (basis k))) c b p *
              hamiltonPField (I := I) g x
                (vec3 (I := I) (basis c) (basis a) (basis p))))) +
        2 * ∑ c : Fin n, ∑ p : Fin n,
          metricRicci (I := I) (M := M) g x
              (vec2 (I := I) (basis c) (basis p)) *
            hamiltonNablaPField (I := I) g x
              (vec4 (I := I) (basis c) (basis p) (basis a) (basis b)) := by
  rw [hamiltonDivPTimeDerivativeField_apply_orthonormal
    (I := I) g basis horth]
  refine congrArg₂ (fun u v : Real => u + 2 * v) ?_ rfl
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hamiltonNablaPTimeVariationField_apply_orthonormal
    (I := I) g basis horth]
  simp_rw [ricciFlowConnectionVariationField_apply (I := I) g x]
  rfl

private theorem hamiltonDivPAt_apply_ricciEnd_first_orthonormal
    [T2Space M]
    {n : Nat}
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (a b : Fin n) :
    hamiltonDivPAt (I := I) g x
        (vec2 (I := I)
          (ricciEndAt (I := I) g
            (metricRicci (I := I) (M := M) g x) (basis a))
          (basis b)) =
      ∑ p : Fin n,
        metricRicci (I := I) (M := M) g x
            (vec2 (I := I) (basis a) (basis p)) *
          (∑ c : Fin n,
            hamiltonNablaPField (I := I) g x
              (vec4 (I := I) (basis c) (basis c) (basis p) (basis b))) := by
  classical
  have hinv := metricInverseInBasis_of_orthonormal (I := I) g basis horth
  rw [tensor02At_apply_ricciEnd_first_orthonormal
    (I := I) g basis horth (metricRicci (I := I) (M := M) g x)
      (hamiltonDivPAt (I := I) g x) a b]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  have hdiv := hamiltonDivPAt_apply_eq_trace_hamiltonNablaP
    (I := I) g basis (fun i j => if i = j then (1 : Real) else 0) hinv
      (basis p) (basis b)
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] using hdiv

private theorem hamiltonDivPAt_apply_ricciEnd_second_orthonormal
    [T2Space M]
    {n : Nat}
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (a b : Fin n) :
    hamiltonDivPAt (I := I) g x
        (vec2 (I := I) (basis a)
          (ricciEndAt (I := I) g
            (metricRicci (I := I) (M := M) g x) (basis b))) =
      ∑ p : Fin n,
        metricRicci (I := I) (M := M) g x
            (vec2 (I := I) (basis b) (basis p)) *
          (∑ c : Fin n,
            hamiltonNablaPField (I := I) g x
              (vec4 (I := I) (basis c) (basis c) (basis a) (basis p))) := by
  classical
  have hinv := metricInverseInBasis_of_orthonormal (I := I) g basis horth
  rw [tensor02At_apply_ricciEnd_second_orthonormal
    (I := I) g basis horth (metricRicci (I := I) (M := M) g x)
      (hamiltonDivPAt (I := I) g x) a b]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  have hdiv := hamiltonDivPAt_apply_eq_trace_hamiltonNablaP
    (I := I) g basis (fun i j => if i = j then (1 : Real) else 0) hinv
      (basis a) (basis p)
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] using hdiv

private theorem hamiltonDivPTimeDerivativeField_add_ricciEnd_eq_uhlenbeck_trace_of_orthonormal
    [T2Space M]
    {n : Nat}
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (a b : Fin n) :
    hamiltonDivPTimeDerivativeField (I := I) g x
          (vec2 (I := I) (basis a) (basis b)) +
        hamiltonDivPAt (I := I) g x
          (vec2 (I := I)
            (ricciEndAt (I := I) g
              (metricRicci (I := I) (M := M) g x) (basis a))
            (basis b)) +
        hamiltonDivPAt (I := I) g x
          (vec2 (I := I) (basis a)
            (ricciEndAt (I := I) g
              (metricRicci (I := I) (M := M) g x) (basis b))) =
      ∑ c : Fin n,
        uhlenbeckTimeDerivativeOfCovariantDerivative
          (fun i j => metricRicci (I := I) (M := M) g x
            (vec2 (I := I) (basis i) (basis j)))
          (fun i j k => metricNablaRic (I := I) (M := M) g x
            (vec3 (I := I) (basis i) (basis j) (basis k)))
          (fun slots : Fin 3 -> Fin n => hamiltonPField (I := I) g x
            (vec3 (I := I)
              (basis (slots 0)) (basis (slots 1)) (basis (slots 2))))
          (fun d slots => hamiltonNablaPField (I := I) g x
            (vec4 (I := I)
              (basis d) (basis (slots 0)) (basis (slots 1)) (basis (slots 2))))
          (fun d slots => hamiltonNablaPTimeDerivativeField (I := I) g x
            (vec4 (I := I)
              (basis d) (basis (slots 0)) (basis (slots 1)) (basis (slots 2))))
          c (fun r : Fin 3 => if r = 0 then c else if r = 1 then a else b) := by
  have hRic (i j : Fin n) :
      metricRicci (I := I) (M := M) g x
          (vec2 (I := I) (basis i) (basis j)) =
        metricRicci (I := I) (M := M) g x
          (vec2 (I := I) (basis j) (basis i)) :=
    metricRicciAt_symm (I := I) (M := M) g x (basis i) (basis j)
  rw [hamiltonDivPTimeDerivativeField_apply_orthonormal_expanded
      (I := I) g basis horth,
    hamiltonDivPAt_apply_ricciEnd_first_orthonormal
      (I := I) g basis horth,
    hamiltonDivPAt_apply_ricciEnd_second_orthonormal
      (I := I) g basis horth]
  exact (uhlenbeck_time_derivative_trace_expand
    (fun i j => metricRicci (I := I) (M := M) g x
      (vec2 (I := I) (basis i) (basis j)))
    (fun i j k => metricNablaRic (I := I) (M := M) g x
      (vec3 (I := I) (basis i) (basis j) (basis k)))
    (fun i j k => hamiltonPField (I := I) g x
      (vec3 (I := I) (basis i) (basis j) (basis k)))
    (fun i j k l => hamiltonNablaPField (I := I) g x
      (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
    (fun i j k l => hamiltonNablaPTimeDerivativeField (I := I) g x
      (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
    hRic a b).symm

private theorem hamiltonDivPAt_hasDerivWithinAt_oneTimeUhlenbeckVector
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
    HasDerivWithinAt
      (fun s : Real => hamiltonDivPAt (I := I) (S.base.metric s) x
        (vec2 (I := I)
          (oneTimeUhlenbeckVector
            (I := I) (S.base.metric (t : Real)) (t : Real) s (basis a))
          (oneTimeUhlenbeckVector
            (I := I) (S.base.metric (t : Real)) (t : Real) s (basis b))))
      (∑ c : Fin n,
        uhlenbeckTimeDerivativeOfCovariantDerivative
          (fun i j => metricRicci (I := I) (M := M)
            (S.base.metric (t : Real)) x
              (vec2 (I := I) (basis i) (basis j)))
          (fun i j k => metricNablaRic (I := I) (M := M)
            (S.base.metric (t : Real)) x
              (vec3 (I := I) (basis i) (basis j) (basis k)))
          (fun slots : Fin 3 -> Fin n => hamiltonPField
            (I := I) (S.base.metric (t : Real)) x
              (vec3 (I := I)
                (basis (slots 0)) (basis (slots 1)) (basis (slots 2))))
          (fun d slots => hamiltonNablaPField
            (I := I) (S.base.metric (t : Real)) x
              (vec4 (I := I)
                (basis d) (basis (slots 0)) (basis (slots 1)) (basis (slots 2))))
          (fun d slots => hamiltonNablaPTimeDerivativeField
            (I := I) (S.base.metric (t : Real)) x
              (vec4 (I := I)
                (basis d) (basis (slots 0)) (basis (slots 1)) (basis (slots 2))))
          c (fun r : Fin 3 => if r = 0 then c else if r = 1 then a else b))
      D.carrier (t : Real) := by
  let g := S.base.metric (t : Real)
  let Ric := metricRicci (I := I) (M := M) g x
  let RA := ricciEndAt (I := I) g Ric (basis a)
  let RB := ricciEndAt (I := I) g Ric (basis b)
  have hfixed (X Y : TangentSpace I x) :=
    hamiltonDivPAt_hasDerivWithinAt_of_solution
      (I := I) S hS t x (vec2 (I := I) X Y)
  have hchain := tensor02At_hasDerivWithinAt_affine_slots
    (I := I)
    (fun s : Real => hamiltonDivPAt (I := I) (S.base.metric s) x)
    (hamiltonDivPTimeDerivativeField (I := I) g x)
    hfixed (basis a) (basis b) RA RB
  have htrace :=
    hamiltonDivPTimeDerivativeField_add_ricciEnd_eq_uhlenbeck_trace_of_orthonormal
      (I := I) g basis (by simpa only [g] using horth) a b
  refine (hchain.congr_deriv (by simpa only [g, Ric, RA, RB] using htrace)).congr ?_ ?_
  · intro s _
    simp only [oneTimeUhlenbeckVector, g, Ric, RA, RB]
  · simp only [oneTimeUhlenbeckVector, g, Ric, RA, RB]

private theorem hamiltonDivPHeatComponent_add_roughLaplacian_eq_timeDerivative_of_orthonormal
    [T2Space M]
    {n : Nat}
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (a b : Fin n) :
    hamiltonDivPHeatComponent
          (fun i j => metricRicci (I := I) (M := M) g x
            (vec2 (I := I) (basis i) (basis j)))
          (fun i j k => metricNablaRic (I := I) (M := M) g x
            (vec3 (I := I) (basis i) (basis j) (basis k)))
          (fun i j k l => hamiltonNablaPField (I := I) g x
            (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
          (fun i j k l => hamiltonNablaPTimeDerivativeField (I := I) g x
            (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
          (fun i j k l m r => hamiltonNabla3PField (I := I) g x
            (Fin.cons (basis i)
              (vec5 (I := I) (basis j) (basis k) (basis l) (basis m) (basis r))))
          a b +
        hamiltonDivPRoughLaplacianField (I := I) g x
          (vec2 (I := I) (basis a) (basis b)) =
      ∑ c : Fin n,
        uhlenbeckTimeDerivativeOfCovariantDerivative
          (fun i j => metricRicci (I := I) (M := M) g x
            (vec2 (I := I) (basis i) (basis j)))
          (fun i j k => metricNablaRic (I := I) (M := M) g x
            (vec3 (I := I) (basis i) (basis j) (basis k)))
          (fun slots : Fin 3 -> Fin n => hamiltonPField (I := I) g x
            (vec3 (I := I)
              (basis (slots 0)) (basis (slots 1)) (basis (slots 2))))
          (fun d slots => hamiltonNablaPField (I := I) g x
            (vec4 (I := I)
              (basis d) (basis (slots 0)) (basis (slots 1)) (basis (slots 2))))
          (fun d slots => hamiltonNablaPTimeDerivativeField (I := I) g x
            (vec4 (I := I)
              (basis d) (basis (slots 0)) (basis (slots 1)) (basis (slots 2))))
          c (fun r : Fin 3 => if r = 0 then c else if r = 1 then a else b) := by
  rw [hamiltonDivPHeatComponent,
    hamiltonDivPRoughLaplacianField_apply_orthonormal
      (I := I) g basis horth]
  simp_rw [uhlenbeckHeatNablaPComponent]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [sub_add_cancel]
  simp only [hamiltonPComponent, hamiltonPField_apply, hamiltonPAt_apply]

theorem HamiltonHarnack.hamiltonDivPAt_hasDerivWithinAt_oneTimeUhlenbeck_heat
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
    HasDerivWithinAt
      (fun s : Real => hamiltonDivPAt (I := I) (S.base.metric s) x
        (vec2 (I := I)
          (oneTimeUhlenbeckVector
            (I := I) (S.base.metric (t : Real)) (t : Real) s (basis a))
          (oneTimeUhlenbeckVector
            (I := I) (S.base.metric (t : Real)) (t : Real) s (basis b))))
      (hamiltonDivPHeatComponent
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
          a b +
        hamiltonDivPRoughLaplacianField
          (I := I) (S.base.metric (t : Real)) x
            (vec2 (I := I) (basis a) (basis b)))
      D.carrier (t : Real) := by
  have h := hamiltonDivPAt_hasDerivWithinAt_oneTimeUhlenbeckVector
    (I := I) S hS t x basis horth a b
  exact h.congr_deriv
    (hamiltonDivPHeatComponent_add_roughLaplacian_eq_timeDerivative_of_orthonormal
      (I := I) (S.base.metric (t : Real)) basis horth a b).symm

theorem HamiltonHarnack.metricRicciTimeDerivativeField_add_ricciEnd_eq_heat_of_orthonormal
    [T2Space M]
    {n : Nat}
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (a b : Fin n) :
    metricRicciTimeDerivativeField (I := I) g x
          (vec2 (I := I) (basis a) (basis b)) +
        metricRicci (I := I) (M := M) g x
          (vec2 (I := I)
            (ricciEndAt (I := I) g
              (metricRicci (I := I) (M := M) g x) (basis a))
            (basis b)) +
        metricRicci (I := I) (M := M) g x
          (vec2 (I := I) (basis a)
            (ricciEndAt (I := I) g
              (metricRicci (I := I) (M := M) g x) (basis b))) =
      metricTraceFirstTwoField (I := I) (M := M) g
          (metricNabla2Ric (I := I) (M := M) g) x
            (vec2 (I := I) (basis a) (basis b)) +
        hamiltonRicciReactionComponent
          (fun i j k l => metricRm04 (I := I) (M := M) g x
            (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
          (fun i j => metricRicci (I := I) (M := M) g x
            (vec2 (I := I) (basis i) (basis j))) a b := by
  classical
  have hinv := metricInverseInBasis_of_orthonormal (I := I) g basis horth
  have hcurv :
      hamiltonCurvatureRicciField (I := I) g x
          (vec2 (I := I) (basis a) (basis b)) =
        hamiltonCurvatureRicciComponent
          (fun i j k l => metricRm04 (I := I) (M := M) g x
            (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
          (fun i j => metricRicci (I := I) (M := M) g x
            (vec2 (I := I) (basis i) (basis j))) a b := by
    rw [hamiltonCurvatureRicciField_apply_basis
      (I := I) g basis (fun i j => if i = j then (1 : Real) else 0) hinv]
    simp only [hamiltonCurvatureRicciComponent, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
  have hsquare :
      hamiltonRicciSquareField (I := I) g x
          (vec2 (I := I) (basis a) (basis b)) =
        ∑ p : Fin n,
          metricRicci (I := I) (M := M) g x
              (vec2 (I := I) (basis a) (basis p)) *
            metricRicci (I := I) (M := M) g x
              (vec2 (I := I) (basis p) (basis b)) := by
    rw [hamiltonRicciSquareField_apply_basis
      (I := I) g basis (fun i j => if i = j then (1 : Real) else 0) hinv]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have hfirst := tensor02At_apply_ricciEnd_first_orthonormal
    (I := I) g basis horth (metricRicci (I := I) (M := M) g x)
      (metricRicci (I := I) (M := M) g x) a b
  have hsecond := tensor02At_apply_ricciEnd_second_orthonormal
    (I := I) g basis horth (metricRicci (I := I) (M := M) g x)
      (metricRicci (I := I) (M := M) g x) a b
  have hsymm (i j : Fin n) :
      metricRicci (I := I) (M := M) g x
          (vec2 (I := I) (basis i) (basis j)) =
        metricRicci (I := I) (M := M) g x
          (vec2 (I := I) (basis j) (basis i)) :=
    metricRicciAt_symm (I := I) (M := M) g x (basis i) (basis j)
  have hsecond' :
      metricRicci (I := I) (M := M) g x
          (vec2 (I := I) (basis a)
            (ricciEndAt (I := I) g
              (metricRicci (I := I) (M := M) g x) (basis b))) =
        ∑ p : Fin n,
          metricRicci (I := I) (M := M) g x
              (vec2 (I := I) (basis a) (basis p)) *
            metricRicci (I := I) (M := M) g x
              (vec2 (I := I) (basis p) (basis b)) := by
    rw [hsecond]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hsymm b p]
    ring
  rw [metricRicciTimeDerivativeField]
  simp only [ContMDiffSection.coe_add, Pi.add_apply,
    ContMDiffSection.coe_smul, Pi.smul_apply, Tensor0SSpace.add_apply,
    Tensor0SSpace.smul_apply, smul_eq_mul]
  rw [hcurv, hsquare, hfirst, hsecond']
  unfold hamiltonRicciReactionComponent hamiltonCurvatureRicciComponent
  ring

theorem HamiltonHarnack.metricRicci_hasDerivWithinAt_oneTimeUhlenbeck_heat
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
    HasDerivWithinAt
      (fun s : Real => metricRicci (I := I) (M := M) (S.base.metric s) x
        (vec2 (I := I)
          (oneTimeUhlenbeckVector
            (I := I) (S.base.metric (t : Real)) (t : Real) s (basis a))
          (oneTimeUhlenbeckVector
            (I := I) (S.base.metric (t : Real)) (t : Real) s (basis b))))
      (metricTraceFirstTwoField (I := I) (M := M) (S.base.metric (t : Real))
          (metricNabla2Ric (I := I) (M := M) (S.base.metric (t : Real))) x
            (vec2 (I := I) (basis a) (basis b)) +
        hamiltonRicciReactionComponent
          (fun i j k l => S.base.rm04 (t : Real) x
            (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
          (fun i j => metricRicci (I := I) (M := M)
            (S.base.metric (t : Real)) x
              (vec2 (I := I) (basis i) (basis j))) a b)
      D.carrier (t : Real) := by
  let g := S.base.metric (t : Real)
  let Ric := metricRicci (I := I) (M := M) g x
  let RA := ricciEndAt (I := I) g Ric (basis a)
  let RB := ricciEndAt (I := I) g Ric (basis b)
  have hfixed (X Y : TangentSpace I x) :
      HasDerivWithinAt
        (fun s : Real => metricRicci (I := I) (M := M) (S.base.metric s) x
          (vec2 (I := I) X Y))
        (metricRicciTimeDerivativeField (I := I) g x
          (vec2 (I := I) X Y)) D.carrier (t : Real) := by
    simpa [SolutionOn.ricci, SolutionOn.family, SolutionFamily.ricci,
      SolutionFamily.metric, g] using
        metricRicciTimeDerivativeField_hasDerivWithinAt_of_solution
          (I := I) S hS t x X Y
  have hchain := tensor02At_hasDerivWithinAt_affine_slots
    (I := I)
    (fun s : Real => metricRicci (I := I) (M := M) (S.base.metric s) x)
    (metricRicciTimeDerivativeField (I := I) g x) hfixed
    (basis a) (basis b) RA RB
  have hheat := metricRicciTimeDerivativeField_add_ricciEnd_eq_heat_of_orthonormal
    (I := I) g basis (by simpa only [g] using horth) a b
  refine (hchain.congr_deriv (by
    simpa only [g, Ric, RA, RB, SolutionFamily.rm04] using hheat)).congr ?_ ?_
  · intro s _
    simp only [oneTimeUhlenbeckVector, g, Ric, RA, RB]
  · simp only [oneTimeUhlenbeckVector, g, Ric, RA, RB]

theorem HamiltonHarnack.hamiltonShiftedRicci_hasDerivWithinAt_oneTimeUhlenbeck_heat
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
    HasDerivWithinAt
      (fun s : Real =>
        (1 / (2 * (s - clock.origin))) *
          metricRicci (I := I) (M := M) (S.base.metric s) x
            (vec2 (I := I)
              (oneTimeUhlenbeckVector
                (I := I) (S.base.metric clock.time) clock.time s (basis a))
              (oneTimeUhlenbeckVector
                (I := I) (S.base.metric clock.time) clock.time s (basis b))))
      ((1 / (2 * clock.elapsed)) *
          metricTraceFirstTwoField (I := I) (M := M) (S.base.metric clock.time)
            (metricNabla2Ric (I := I) (M := M) (S.base.metric clock.time)) x
              (vec2 (I := I) (basis a) (basis b)) +
        hamiltonShiftedRicciHeatComponent clock
          (fun i j k l => S.base.rm04 clock.time x
            (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
          (fun i j => metricRicci (I := I) (M := M)
            (S.base.metric clock.time) x
              (vec2 (I := I) (basis i) (basis j))) a b)
      D.carrier clock.time := by
  let t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D :=
    ⟨clock.time, ht⟩
  have hsub : HasDerivAt (fun s : Real => s - clock.origin) 1 clock.time :=
    (hasDerivAt_id clock.time).sub_const clock.origin
  have hsubne : clock.time - clock.origin ≠ 0 := by
    simpa only [HarnackClock.elapsed] using clock.elapsed_ne_zero
  have hcoef : HasDerivWithinAt
      (fun s : Real => 1 / (2 * (s - clock.origin)))
      (-(1 / (2 * clock.elapsed ^ 2))) D.carrier clock.time := by
    have hinv := hsub.inv hsubne
    have hscaled := HasDerivAt.const_mul (1 / 2 : Real) hinv
    refine ((hscaled.congr_of_eventuallyEq ?_).congr_deriv ?_).hasDerivWithinAt
    · filter_upwards [] with s
      simp only [one_div, Pi.inv_apply]
      rw [mul_inv_rev]
      norm_num
      ring
    · simp only [HarnackClock.elapsed]
      field_simp [hsubne]
  have hric := metricRicci_hasDerivWithinAt_oneTimeUhlenbeck_heat
    (I := I) S hS t x basis horth a b
  have hprod := hcoef.mul hric
  refine hprod.congr_deriv ?_
  simp only [oneTimeUhlenbeckVector, t, sub_self, zero_smul, add_zero]
  unfold hamiltonShiftedRicciHeatComponent hamiltonRicciReactionComponent
  simp only [HarnackClock.elapsed] at hsubne ⊢
  rw [SolutionFamily.rm04]
  field_simp [hsubne]
  ring

end DifferentialGeometry.PDE.RicciFlow
