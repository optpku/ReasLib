/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Evolution.MovingFrame
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Evolution.Identities

/-! # Heat equations for the curvature and Hamilton tensors -/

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

private theorem rm04_hasDerivWithinAt_oneTimeUhlenbeck_heat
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
    (a b c d : Fin n) :
    HasDerivWithinAt
      (fun s : Real => S.base.rm04 s x
        (vec4 (I := I)
          (oneTimeUhlenbeckVector
            (I := I) (S.base.metric (t : Real)) (t : Real) s (basis a))
          (oneTimeUhlenbeckVector
            (I := I) (S.base.metric (t : Real)) (t : Real) s (basis b))
          (oneTimeUhlenbeckVector
            (I := I) (S.base.metric (t : Real)) (t : Real) s (basis c))
          (oneTimeUhlenbeckVector
            (I := I) (S.base.metric (t : Real)) (t : Real) s (basis d))))
      (hamiltonRmRoughLaplacianField (I := I) S (t : Real) x
          (vec4 (I := I) (basis a) (basis b) (basis c) (basis d)) +
        hamiltonRmReactionComponent
          (hamiltonRmComponentOfSolution (I := I) S (t : Real) x basis)
          a b c d)
      D.carrier (t : Real) := by
  classical
  let g := S.base.metric (t : Real)
  let RicT := metricRicci (I := I) (M := M) g x
  let R := hamiltonRmComponentOfSolution (I := I) S (t : Real) x basis
  let Ric := hamiltonRicciComponentOfSolution (I := I) S (t : Real) x basis
  let slots : Fin 4 -> Fin n := fun q =>
    if q = 0 then a else if q = 1 then b else if q = 2 then c else d
  let RA := ricciEndAt (I := I) g RicT (basis a)
  let RB := ricciEndAt (I := I) g RicT (basis b)
  let RC := ricciEndAt (I := I) g RicT (basis c)
  let RD := ricciEndAt (I := I) g RicT (basis d)
  have hslots : (fun q => basis (slots q)) =
      vec4 (I := I) (basis a) (basis b) (basis c) (basis d) := by
    funext q
    fin_cases q <;> rfl
  have hbase := rm04Base_of_solution_any
    (I := I) S hS t x basis horth slots
  rw [hslots] at hbase
  have hdiff (A B C D : TangentSpace I x) :=
    rm04Base_differentiableWithinAt_of_solution
      (I := I) S hS t x basis horth (vec4 (I := I) A B C D)
  have hmove := tensor04At_hasDerivWithinAt_affine_slots
    (I := I) (fun s : Real => S.base.rm04 s x)
    (tensor0SComponent (I := I)
        (metricTrace0S2TensorInBasis (I := I) basis
          (identityInvMetric (Idx := Fin n))
          (nablaKRm04Field (I := I) S (t : Real) 2 x))
        (fun i => basis i) slots +
      DifferentialGeometry.Geometry.Connection.hamiltonRmReact
        (fun q : Fin 4 -> Fin n =>
          S.base.rm04 (t : Real) x (fun p => basis (q p))) slots)
    (basis a) (basis b) (basis c) (basis d) RA RB RC RD hbase hdiff
  have hrough := hamiltonRmRoughLaplacianField_eq_component_orthonormal
    (I := I) S (t : Real) basis horth slots
  rw [hslots] at hrough
  have hRfun :
      (fun q : Fin 4 -> Fin n =>
        S.base.rm04 (t : Real) x (fun p => basis (q p))) =
        fun q => R (q 0) (q 1) (q 2) (q 3) := by
    funext q
    apply congrArg (S.base.rm04 (t : Real) x)
    funext p
    fin_cases p <;> rfl
  have hslotsMatrix : slots = ![a, b, c, d] := by
    funext q
    fin_cases q <;> rfl
  have h0left :
      Function.update (fun i => basis (slots i)) (0 : Fin 4)
          (ricciEndAt (I := I) g RicT (basis (slots 0))) =
        vec4 (I := I) RA (basis b) (basis c) (basis d) := by
    funext q
    fin_cases q <;> simp [slots, Function.update, vec4, RA]
  have h0right (p : Fin n) :
      Function.update (fun i => basis (slots i)) (0 : Fin 4) (basis p) =
        vec4 (I := I) (basis p) (basis b) (basis c) (basis d) := by
    funext q
    fin_cases q <;> simp [slots, Function.update, vec4]
  have h0core := tensor04At_apply_ricciEnd_slot_orthonormal
    (I := I) g basis horth RicT (S.base.rm04 (t : Real) x) slots (0 : Fin 4)
  rw [h0left] at h0core
  simp_rw [h0right] at h0core
  have h0 :
      S.base.rm04 (t : Real) x
          (vec4 (I := I) RA (basis b) (basis c) (basis d)) =
        ∑ p : Fin n, Ric a p * R p b c d := by
    simpa only [slots, ↓reduceIte, Ric, RicT, R,
      hamiltonRicciComponentOfSolution, hamiltonRmComponentOfSolution, g] using h0core
  have h1left :
      Function.update (fun i => basis (slots i)) (1 : Fin 4)
          (ricciEndAt (I := I) g RicT (basis (slots 1))) =
        vec4 (I := I) (basis a) RB (basis c) (basis d) := by
    funext q
    fin_cases q <;> simp [slots, Function.update, vec4, RB]
  have h1right (p : Fin n) :
      Function.update (fun i => basis (slots i)) (1 : Fin 4) (basis p) =
        vec4 (I := I) (basis a) (basis p) (basis c) (basis d) := by
    funext q
    fin_cases q <;> simp [slots, Function.update, vec4]
  have h1core := tensor04At_apply_ricciEnd_slot_orthonormal
    (I := I) g basis horth RicT (S.base.rm04 (t : Real) x) slots (1 : Fin 4)
  rw [h1left] at h1core
  simp_rw [h1right] at h1core
  have hslots1 : slots (1 : Fin 4) = b := by simp [slots]
  rw [hslots1] at h1core
  have h1 :
      S.base.rm04 (t : Real) x
          (vec4 (I := I) (basis a) RB (basis c) (basis d)) =
        ∑ p : Fin n, Ric b p * R a p c d := by
    simpa only [Ric, RicT, R,
      hamiltonRicciComponentOfSolution, hamiltonRmComponentOfSolution, g] using h1core
  have h2left :
      Function.update (fun i => basis (slots i)) (2 : Fin 4)
          (ricciEndAt (I := I) g RicT (basis (slots 2))) =
        vec4 (I := I) (basis a) (basis b) RC (basis d) := by
    funext q
    fin_cases q <;> simp [slots, Function.update, vec4, RC]
  have h2right (p : Fin n) :
      Function.update (fun i => basis (slots i)) (2 : Fin 4) (basis p) =
        vec4 (I := I) (basis a) (basis b) (basis p) (basis d) := by
    funext q
    fin_cases q <;> simp [slots, Function.update, vec4]
  have h2core := tensor04At_apply_ricciEnd_slot_orthonormal
    (I := I) g basis horth RicT (S.base.rm04 (t : Real) x) slots (2 : Fin 4)
  rw [h2left] at h2core
  simp_rw [h2right] at h2core
  have hslots2 : slots (2 : Fin 4) = c := by simp [slots]
  rw [hslots2] at h2core
  have h2 :
      S.base.rm04 (t : Real) x
          (vec4 (I := I) (basis a) (basis b) RC (basis d)) =
        ∑ p : Fin n, Ric c p * R a b p d := by
    simpa only [Ric, RicT, R,
      hamiltonRicciComponentOfSolution, hamiltonRmComponentOfSolution, g] using h2core
  have h3left :
      Function.update (fun i => basis (slots i)) (3 : Fin 4)
          (ricciEndAt (I := I) g RicT (basis (slots 3))) =
        vec4 (I := I) (basis a) (basis b) (basis c) RD := by
    funext q
    fin_cases q <;> simp [slots, Function.update, vec4, RD]
  have h3right (p : Fin n) :
      Function.update (fun i => basis (slots i)) (3 : Fin 4) (basis p) =
        vec4 (I := I) (basis a) (basis b) (basis c) (basis p) := by
    funext q
    fin_cases q <;> simp [slots, Function.update, vec4]
  have h3core := tensor04At_apply_ricciEnd_slot_orthonormal
    (I := I) g basis horth RicT (S.base.rm04 (t : Real) x) slots (3 : Fin 4)
  rw [h3left] at h3core
  simp_rw [h3right] at h3core
  have hslots3 : slots (3 : Fin 4) = d := by simp [slots]
  rw [hslots3] at h3core
  have h3 :
      S.base.rm04 (t : Real) x
          (vec4 (I := I) (basis a) (basis b) (basis c) RD) =
        ∑ p : Fin n, Ric d p * R a b c p := by
    simpa only [Ric, RicT, R,
      hamiltonRicciComponentOfSolution, hamiltonRmComponentOfSolution, g] using h3core
  have hRm := hamilton_rm_components_symm_of_solution
    (I := I) S t x basis
  have hTrace := hamilton_curvature_ricci_trace_components_of_solution
    (I := I) S t x basis horth
  have hreaction := hamiltonRmReact_add_ricci_slot_actions
    R Ric hRm hTrace a b c d
  have hderiv :
      (tensor0SComponent (I := I)
          (metricTrace0S2TensorInBasis (I := I) basis
            (identityInvMetric (Idx := Fin n))
            (nablaKRm04Field (I := I) S (t : Real) 2 x))
          (fun i => basis i) slots +
        DifferentialGeometry.Geometry.Connection.hamiltonRmReact
          (fun q : Fin 4 -> Fin n =>
            S.base.rm04 (t : Real) x (fun p => basis (q p))) slots +
        S.base.rm04 (t : Real) x
          (vec4 (I := I) RA (basis b) (basis c) (basis d)) +
        S.base.rm04 (t : Real) x
          (vec4 (I := I) (basis a) RB (basis c) (basis d)) +
        S.base.rm04 (t : Real) x
          (vec4 (I := I) (basis a) (basis b) RC (basis d)) +
        S.base.rm04 (t : Real) x
          (vec4 (I := I) (basis a) (basis b) (basis c) RD)) =
        hamiltonRmRoughLaplacianField (I := I) S (t : Real) x
          (vec4 (I := I) (basis a) (basis b) (basis c) (basis d)) +
        hamiltonRmReactionComponent R a b c d := by
    rw [hrough, hRfun, hslotsMatrix, h0, h1, h2, h3]
    linear_combination hreaction
  refine (hmove.congr_deriv hderiv).congr ?_ ?_
  · intro s _
    simp only [oneTimeUhlenbeckVector, g, RicT, RA, RB, RC, RD]
  · simp only [oneTimeUhlenbeckVector, g, RicT, RA, RB, RC, RD]

private theorem rm04_hasDerivWithinAt_oneTimeUhlenbeck_external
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
    (a c d b : Fin n) :
    HasDerivWithinAt
      (fun s : Real => S.base.rm04 s x
        (vec4 (I := I)
          (oneTimeUhlenbeckVector
            (I := I) (S.base.metric (t : Real)) (t : Real) s (basis a))
          (basis c) (basis d)
          (oneTimeUhlenbeckVector
            (I := I) (S.base.metric (t : Real)) (t : Real) s (basis b))))
      (hamiltonRmRoughLaplacianField (I := I) S (t : Real) x
          (vec4 (I := I) (basis a) (basis c) (basis d) (basis b)) +
        DifferentialGeometry.Geometry.Connection.hamiltonRmReact
          (fun q : Fin 4 -> Fin n =>
            S.base.rm04 (t : Real) x (fun p => basis (q p))) ![a, c, d, b] +
        S.base.rm04 (t : Real) x
          (vec4 (I := I)
            (ricciEndAt (I := I) (S.base.metric (t : Real))
              (metricRicci (I := I) (M := M) (S.base.metric (t : Real)) x)
              (basis a))
            (basis c) (basis d) (basis b)) +
        S.base.rm04 (t : Real) x
          (vec4 (I := I) (basis a) (basis c) (basis d)
            (ricciEndAt (I := I) (S.base.metric (t : Real))
              (metricRicci (I := I) (M := M) (S.base.metric (t : Real)) x)
              (basis b))))
      D.carrier (t : Real) := by
  classical
  let g := S.base.metric (t : Real)
  let RicT := metricRicci (I := I) (M := M) g x
  let slots : Fin 4 -> Fin n := ![a, c, d, b]
  let RA := ricciEndAt (I := I) g RicT (basis a)
  let RB := ricciEndAt (I := I) g RicT (basis b)
  have hslots : (fun q => basis (slots q)) =
      vec4 (I := I) (basis a) (basis c) (basis d) (basis b) := by
    funext q
    fin_cases q <;> rfl
  have hbase := rm04Base_of_solution_any
    (I := I) S hS t x basis horth slots
  rw [hslots] at hbase
  have hdiff (A B C D : TangentSpace I x) :=
    rm04Base_differentiableWithinAt_of_solution
      (I := I) S hS t x basis horth (vec4 (I := I) A B C D)
  have hmove := tensor04At_hasDerivWithinAt_affine_slots
    (I := I) (fun s : Real => S.base.rm04 s x)
    (tensor0SComponent (I := I)
        (metricTrace0S2TensorInBasis (I := I) basis
          (identityInvMetric (Idx := Fin n))
          (nablaKRm04Field (I := I) S (t : Real) 2 x))
        (fun i => basis i) slots +
      DifferentialGeometry.Geometry.Connection.hamiltonRmReact
        (fun q : Fin 4 -> Fin n =>
          S.base.rm04 (t : Real) x (fun p => basis (q p))) slots)
    (basis a) (basis c) (basis d) (basis b) RA 0 0 RB hbase hdiff
  have hrough := hamiltonRmRoughLaplacianField_eq_component_orthonormal
    (I := I) S (t : Real) basis horth slots
  rw [hslots] at hrough
  have hzero1 :
      S.base.rm04 (t : Real) x
        (vec4 (I := I) (basis a) 0 (basis d) (basis b)) = 0 := by
    have hvec :
        vec4 (I := I) (basis a) 0 (basis d) (basis b) =
          Function.update
            (vec4 (I := I) (basis a) (basis c) (basis d) (basis b))
            (1 : Fin 4) 0 := by
      funext q
      fin_cases q <;> rfl
    rw [hvec]
    exact (S.base.rm04 (t : Real) x).map_update_zero _ (1 : Fin 4)
  have hzero2 :
      S.base.rm04 (t : Real) x
        (vec4 (I := I) (basis a) (basis c) 0 (basis b)) = 0 := by
    have hvec :
        vec4 (I := I) (basis a) (basis c) 0 (basis b) =
          Function.update
            (vec4 (I := I) (basis a) (basis c) (basis d) (basis b))
            (2 : Fin 4) 0 := by
      funext q
      fin_cases q <;> rfl
    rw [hvec]
    exact (S.base.rm04 (t : Real) x).map_update_zero _ (2 : Fin 4)
  refine (hmove.congr_deriv ?_).congr ?_ ?_
  · rw [hrough]
    rw [hzero1, hzero2]
    simp [slots, RA, RB, g, RicT]
  · intro s _
    simp [oneTimeUhlenbeckVector, g, RicT, RA, RB]
  · simp [oneTimeUhlenbeckVector, g, RicT, RA, RB]

private noncomputable def oneTimeUhlenbeckCurvatureRicciComponent
    [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (a b : Fin n) (s : Real) : Real :=
  ∑ c : Fin n, ∑ d : Fin n,
    S.base.rm04 s x
        (vec4 (I := I)
          (oneTimeUhlenbeckVector
            (I := I) (S.base.metric t) t s (basis a))
          (oneTimeUhlenbeckVector
            (I := I) (S.base.metric t) t s (basis c))
          (oneTimeUhlenbeckVector
            (I := I) (S.base.metric t) t s (basis d))
          (oneTimeUhlenbeckVector
            (I := I) (S.base.metric t) t s (basis b))) *
      metricRicci (I := I) (M := M) (S.base.metric s) x
        (vec2 (I := I)
          (oneTimeUhlenbeckVector
            (I := I) (S.base.metric t) t s (basis c))
          (oneTimeUhlenbeckVector
            (I := I) (S.base.metric t) t s (basis d)))

private theorem oneTimeUhlenbeckCurvatureRicciComponent_hasDerivWithinAt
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
      (oneTimeUhlenbeckCurvatureRicciComponent
        (I := I) S (t : Real) x basis a b)
      (∑ c : Fin n, ∑ d : Fin n,
        ((hamiltonRmRoughLaplacianField (I := I) S (t : Real) x
              (vec4 (I := I) (basis a) (basis c) (basis d) (basis b)) +
            hamiltonRmReactionComponent
              (hamiltonRmComponentOfSolution (I := I) S (t : Real) x basis)
              a c d b) *
          hamiltonRicciComponentOfSolution (I := I) S (t : Real) x basis c d +
        hamiltonRmComponentOfSolution (I := I) S (t : Real) x basis a c d b *
          (metricTraceFirstTwoField (I := I) (M := M)
                (S.base.metric (t : Real))
                (metricNabla2Ric (I := I) (M := M)
                  (S.base.metric (t : Real))) x
              (vec2 (I := I) (basis c) (basis d)) +
            hamiltonRicciReactionComponent
              (hamiltonRmComponentOfSolution (I := I) S (t : Real) x basis)
              (hamiltonRicciComponentOfSolution
                (I := I) S (t : Real) x basis) c d)))
      D.carrier (t : Real) := by
  classical
  unfold oneTimeUhlenbeckCurvatureRicciComponent
  refine HasDerivWithinAt.fun_sum ?_
  intro c _
  refine HasDerivWithinAt.fun_sum ?_
  intro d _
  have hRm := rm04_hasDerivWithinAt_oneTimeUhlenbeck_heat
    (I := I) S hS t x basis horth a c d b
  have hRic := metricRicci_hasDerivWithinAt_oneTimeUhlenbeck_heat
    (I := I) S hS t x basis horth c d
  refine (hRm.mul hRic).congr_deriv ?_
  simp only [oneTimeUhlenbeckVector, sub_self, zero_smul, add_zero]
  rfl

private theorem hamiltonCurvatureRicciAt_hasDerivWithinAt_oneTimeUhlenbeck_raw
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
    let rawRmDt := fun c d =>
      hamiltonRmRoughLaplacianField (I := I) S (t : Real) x
          (vec4 (I := I) (basis a) (basis c) (basis d) (basis b)) +
        DifferentialGeometry.Geometry.Connection.hamiltonRmReact
          (fun q : Fin 4 -> Fin n =>
            S.base.rm04 (t : Real) x (fun p => basis (q p))) ![a, c, d, b] +
        S.base.rm04 (t : Real) x
          (vec4 (I := I)
            (ricciEndAt (I := I) (S.base.metric (t : Real))
              (metricRicci (I := I) (M := M) (S.base.metric (t : Real)) x)
              (basis a))
            (basis c) (basis d) (basis b)) +
        S.base.rm04 (t : Real) x
          (vec4 (I := I) (basis a) (basis c) (basis d)
            (ricciEndAt (I := I) (S.base.metric (t : Real))
              (metricRicci (I := I) (M := M) (S.base.metric (t : Real)) x)
              (basis b)))
    let ricDt := fun c d =>
      metricRicciTimeDerivativeField (I := I) (S.base.metric (t : Real)) x
        (vec2 (I := I) (basis c) (basis d))
    HasDerivWithinAt
      (fun s : Real =>
        hamiltonCurvatureRicciAt (I := I) (S.base.metric s) x
          (vec2 (I := I)
            (oneTimeUhlenbeckVector
              (I := I) (S.base.metric (t : Real)) (t : Real) s (basis a))
            (oneTimeUhlenbeckVector
              (I := I) (S.base.metric (t : Real)) (t : Real) s (basis b))))
      ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          2 * Ric i j * R a k i b * Ric k j) +
        (∑ i : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          2 * Ric k l * R a k i b * Ric l i) +
        ∑ c : Fin n, ∑ d : Fin n,
          (rawRmDt c d * Ric c d + R a c d b * ricDt c d))
      D.carrier (t : Real) := by
  classical
  dsimp only
  let g := S.base.metric (t : Real)
  let R := hamiltonRmComponentOfSolution (I := I) S (t : Real) x basis
  let Ric := hamiltonRicciComponentOfSolution (I := I) S (t : Real) x basis
  let rawRmDt := fun c d =>
    hamiltonRmRoughLaplacianField (I := I) S (t : Real) x
        (vec4 (I := I) (basis a) (basis c) (basis d) (basis b)) +
      DifferentialGeometry.Geometry.Connection.hamiltonRmReact
        (fun q : Fin 4 -> Fin n =>
          S.base.rm04 (t : Real) x (fun p => basis (q p))) ![a, c, d, b] +
      S.base.rm04 (t : Real) x
        (vec4 (I := I)
          (ricciEndAt (I := I) g
            (metricRicci (I := I) (M := M) g x) (basis a))
          (basis c) (basis d) (basis b)) +
      S.base.rm04 (t : Real) x
        (vec4 (I := I) (basis a) (basis c) (basis d)
          (ricciEndAt (I := I) g
            (metricRicci (I := I) (M := M) g x) (basis b)))
  let ricDt := fun c d =>
    metricRicciTimeDerivativeField (I := I) g x
      (vec2 (I := I) (basis c) (basis d))
  let gInv := fun s : Real =>
    basisInvMetric (I := I) (S.base.metric s) x basis
  let A := fun s : Real =>
    oneTimeUhlenbeckVector (I := I) g (t : Real) s (basis a)
  let B := fun s : Real =>
    oneTimeUhlenbeckVector (I := I) g (t : Real) s (basis b)
  let Rm := fun s c d =>
    S.base.rm04 s x (vec4 (I := I) (A s) (basis c) (basis d) (B s))
  let Ricci := fun s c d =>
    metricRicci (I := I) (M := M) (S.base.metric s) x
      (vec2 (I := I) (basis c) (basis d))
  have hinv (s : Real) : MetricInverseInBasis
      (I := I) (M := M) (S.base.metric s) x basis (gInv s) := by
    simpa only [gInv] using
      basisInvMetric_isInverse (I := I) (S.base.metric s) x basis
  have hdeltaFun : gInv (t : Real) = identityInvMetric (Idx := Fin n) := by
    exact MetricInverseInBasis.unique (I := I) (S.base.metric (t : Real)) x basis _ _
      (hinv (t : Real))
      (metricInverseInBasis_identity_of_orthonormal
        (I := I) (S.base.metric (t : Real)) basis horth)
  have hdelta (i j : Fin n) :
      gInv (t : Real) i j = if i = j then (1 : Real) else 0 := by
    rw [hdeltaFun]
    rfl
  have hInv (i j : Fin n) :
      HasDerivWithinAt (fun s : Real => gInv s i j) (2 * Ric i j)
        D.carrier (t : Real) := by
    have h := basisInvMetric_hasDerivWithinAt_of_solution
      (I := I) S hS t x basis i j
    have h' : HasDerivWithinAt (fun s : Real => gInv s i j)
        (2 * (∑ p : Fin n, ∑ q : Fin n,
          gInv (t : Real) i p * gInv (t : Real) j q * Ric p q))
        D.carrier (t : Real) := by
      simpa only [gInv, Ric, hamiltonRicciComponentOfSolution] using h
    refine h'.congr_deriv ?_
    simp [hdelta]
  have hRm (c d : Fin n) :
      HasDerivWithinAt (fun s : Real => Rm s c d) (rawRmDt c d)
        D.carrier (t : Real) := by
    simpa only [Rm, A, B, rawRmDt, g] using
      rm04_hasDerivWithinAt_oneTimeUhlenbeck_external
        (I := I) S hS t x basis horth a c d b
  have hRic (c d : Fin n) :
      HasDerivWithinAt (fun s : Real => Ricci s c d) (ricDt c d)
        D.carrier (t : Real) := by
    simpa [Ricci, ricDt, SolutionOn.ricci, SolutionOn.family,
      SolutionFamily.ricci, SolutionFamily.metric, g] using
      metricRicciTimeDerivativeField_hasDerivWithinAt_of_solution
        (I := I) S hS t x (basis c) (basis d)
  have hRmAt (c d : Fin n) : Rm (t : Real) c d = R a c d b := by
    simp [Rm, A, B, R, oneTimeUhlenbeckVector,
      hamiltonRmComponentOfSolution]
  have hRicAt (c d : Fin n) : Ricci (t : Real) c d = Ric c d := by
    simp [Ricci, Ric, hamiltonRicciComponentOfSolution]
  have hinner (i j : Fin n) :=
    HasDerivWithinAt.fun_sum
      (u := (Finset.univ : Finset (Fin n)))
      (fun k _ => HasDerivWithinAt.fun_sum
        (u := (Finset.univ : Finset (Fin n)))
        (fun l _ => (hInv k l).mul ((hRm k i).mul (hRic l j))))
  have hraw :=
    HasDerivWithinAt.fun_sum
      (u := (Finset.univ : Finset (Fin n)))
      (fun i _ => HasDerivWithinAt.fun_sum
        (u := (Finset.univ : Finset (Fin n)))
        (fun j _ => (hInv i j).mul (hinner i j)))
  refine (hraw.congr_deriv ?_).congr ?_ ?_
  · have hRawRmSwap :
        (∑ d : Fin n, ∑ c : Fin n, rawRmDt c d * Ric c d) =
          ∑ c : Fin n, ∑ d : Fin n, rawRmDt c d * Ric c d :=
      Finset.sum_comm
    have hRicDtSwap :
        (∑ d : Fin n, ∑ c : Fin n, R a c d b * ricDt c d) =
          ∑ c : Fin n, ∑ d : Fin n, R a c d b * ricDt c d :=
      Finset.sum_comm
    change _ =
      ((∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          2 * Ric i j * R a k i b * Ric k j) +
        (∑ i : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          2 * Ric k l * R a k i b * Ric l i) +
        ∑ c : Fin n, ∑ d : Fin n,
          (rawRmDt c d * Ric c d + R a c d b * ricDt c d))
    simp only [hdelta, hRmAt, hRicAt, Pi.mul_apply, ite_mul,
      one_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.mul_sum]
    rw [hRawRmSwap, hRicDtSwap]
    ring_nf
  · intro s _hs
    simpa only [gInv, Rm, Ricci, A, B, g, SolutionFamily.rm04,
      Pi.mul_apply] using
      (hamiltonCurvatureRicciAt_apply
        (I := I) (S.base.metric s) basis (gInv s) (hinv s) (A s) (B s))
  · simpa only [gInv, Rm, Ricci, A, B, g, SolutionFamily.rm04,
      Pi.mul_apply] using
      (hamiltonCurvatureRicciAt_apply
        (I := I) (S.base.metric (t : Real)) basis (gInv (t : Real))
          (hinv (t : Real)) (A (t : Real)) (B (t : Real)))

theorem HamiltonHarnack.hamiltonCurvatureRicciAt_hasDerivWithinAt_oneTimeUhlenbeck_heat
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
      (∑ c : Fin n, ∑ d : Fin n,
        ((hamiltonRmRoughLaplacianField (I := I) S (t : Real) x
              (vec4 (I := I) (basis a) (basis c) (basis d) (basis b)) +
            hamiltonRmReactionComponent R a c d b) * Ric c d +
          R a c d b *
            (metricTraceFirstTwoField (I := I) (M := M)
                  (S.base.metric (t : Real))
                  (metricNabla2Ric (I := I) (M := M)
                    (S.base.metric (t : Real))) x
                (vec2 (I := I) (basis c) (basis d)) +
              hamiltonRicciReactionComponent R Ric c d)))
      D.carrier (t : Real) := by
  classical
  dsimp only
  let g := S.base.metric (t : Real)
  let RicT := metricRicci (I := I) (M := M) g x
  let R := hamiltonRmComponentOfSolution (I := I) S (t : Real) x basis
  let Ric := hamiltonRicciComponentOfSolution (I := I) S (t : Real) x basis
  let lapRm := fun c d =>
    hamiltonRmRoughLaplacianField (I := I) S (t : Real) x
      (vec4 (I := I) (basis a) (basis c) (basis d) (basis b))
  let lapRic := fun c d =>
    metricTraceFirstTwoField (I := I) (M := M) g
      (metricNabla2Ric (I := I) (M := M) g) x
        (vec2 (I := I) (basis c) (basis d))
  let rawRmDt := fun c d =>
    lapRm c d +
      DifferentialGeometry.Geometry.Connection.hamiltonRmReact
        (fun q : Fin 4 -> Fin n =>
          S.base.rm04 (t : Real) x (fun p => basis (q p))) ![a, c, d, b] +
      S.base.rm04 (t : Real) x
        (vec4 (I := I)
          (ricciEndAt (I := I) g RicT (basis a))
          (basis c) (basis d) (basis b)) +
      S.base.rm04 (t : Real) x
        (vec4 (I := I) (basis a) (basis c) (basis d)
          (ricciEndAt (I := I) g RicT (basis b)))
  let ricDt := fun c d =>
    metricRicciTimeDerivativeField (I := I) g x
      (vec2 (I := I) (basis c) (basis d))
  have hRaw := hamiltonCurvatureRicciAt_hasDerivWithinAt_oneTimeUhlenbeck_raw
    (I := I) S hS t x basis horth a b
  dsimp only at hRaw
  refine hRaw.congr_deriv ?_
  have hRicSymm (i j : Fin n) : Ric i j = Ric j i := by
    change metricRicci (I := I) (M := M) g x
        (vec2 (I := I) (basis i) (basis j)) =
      metricRicci (I := I) (M := M) g x
        (vec2 (I := I) (basis j) (basis i))
    exact metricRicciAt_symm (I := I) (M := M) g x (basis i) (basis j)
  have hRmSymm := hamilton_rm_components_symm_of_solution
    (I := I) S t x basis
  have hTrace := hamilton_curvature_ricci_trace_components_of_solution
    (I := I) S t x basis horth
  have hRfun :
      (fun q : Fin 4 -> Fin n =>
        S.base.rm04 (t : Real) x (fun p => basis (q p))) =
        fun q => R (q 0) (q 1) (q 2) (q 3) := by
    funext q
    apply congrArg (S.base.rm04 (t : Real) x)
    funext p
    fin_cases p <;> rfl
  have hExtFirst (c d : Fin n) :
      S.base.rm04 (t : Real) x
          (vec4 (I := I) (ricciEndAt (I := I) g RicT (basis a))
            (basis c) (basis d) (basis b)) =
        ∑ p : Fin n, Ric a p * R p c d b := by
    let slots : Fin 4 -> Fin n := ![a, c, d, b]
    have hcore := tensor04At_apply_ricciEnd_slot_orthonormal
      (I := I) g basis horth RicT (S.base.rm04 (t : Real) x) slots (0 : Fin 4)
    have hleft :
        Function.update (fun i => basis (slots i)) (0 : Fin 4)
            (ricciEndAt (I := I) g RicT (basis (slots 0))) =
          vec4 (I := I) (ricciEndAt (I := I) g RicT (basis a))
            (basis c) (basis d) (basis b) := by
      funext q
      fin_cases q <;> simp [slots, Function.update, vec4]
    have hright (p : Fin n) :
        Function.update (fun i => basis (slots i)) (0 : Fin 4) (basis p) =
          vec4 (I := I) (basis p) (basis c) (basis d) (basis b) := by
      funext q
      fin_cases q <;> simp [slots, Function.update, vec4]
    rw [hleft] at hcore
    simp_rw [hright] at hcore
    have hslots0 : slots (0 : Fin 4) = a := by simp [slots]
    rw [hslots0] at hcore
    simpa only [slots, ↓reduceIte, Ric, RicT, R,
      hamiltonRicciComponentOfSolution, hamiltonRmComponentOfSolution, g] using hcore
  have hExtFourth (c d : Fin n) :
      S.base.rm04 (t : Real) x
          (vec4 (I := I) (basis a) (basis c) (basis d)
            (ricciEndAt (I := I) g RicT (basis b))) =
        ∑ p : Fin n, Ric b p * R a c d p := by
    let slots : Fin 4 -> Fin n := ![a, c, d, b]
    have hcore := tensor04At_apply_ricciEnd_slot_orthonormal
      (I := I) g basis horth RicT (S.base.rm04 (t : Real) x) slots (3 : Fin 4)
    have hleft :
        Function.update (fun i => basis (slots i)) (3 : Fin 4)
            (ricciEndAt (I := I) g RicT (basis (slots 3))) =
          vec4 (I := I) (basis a) (basis c) (basis d)
            (ricciEndAt (I := I) g RicT (basis b)) := by
      funext q
      fin_cases q <;> simp [slots, Function.update, vec4]
    have hright (p : Fin n) :
        Function.update (fun i => basis (slots i)) (3 : Fin 4) (basis p) =
          vec4 (I := I) (basis a) (basis c) (basis d) (basis p) := by
      funext q
      fin_cases q <;> simp [slots, Function.update, vec4]
    rw [hleft] at hcore
    simp_rw [hright] at hcore
    have hslots3 : slots (3 : Fin 4) = b := by simp [slots]
    rw [hslots3] at hcore
    simpa only [slots, ↓reduceIte, Ric, RicT, R,
      hamiltonRicciComponentOfSolution, hamiltonRmComponentOfSolution, g] using hcore
  have hRmHeat (c d : Fin n) :
      rawRmDt c d +
          ((∑ p : Fin n, Ric c p * R a p d b) +
            ∑ p : Fin n, Ric d p * R a c p b) =
        lapRm c d + hamiltonRmReactionComponent R a c d b := by
    have hreaction := hamiltonRmReact_add_ricci_slot_actions
      R Ric hRmSymm hTrace a c d b
    unfold rawRmDt
    rw [hRfun, hExtFirst c d, hExtFourth c d]
    linear_combination hreaction
  have hRicFirst (c d : Fin n) :
      RicT (vec2 (I := I) (ricciEndAt (I := I) g RicT (basis c)) (basis d)) =
        ∑ p : Fin n, Ric c p * Ric p d := by
    simpa only [Ric, RicT, hamiltonRicciComponentOfSolution, g] using
      tensor02At_apply_ricciEnd_first_orthonormal
        (I := I) g basis horth RicT RicT c d
  have hRicSecond (c d : Fin n) :
      RicT (vec2 (I := I) (basis c) (ricciEndAt (I := I) g RicT (basis d))) =
        ∑ p : Fin n, Ric d p * Ric c p := by
    simpa only [Ric, RicT, hamiltonRicciComponentOfSolution, g] using
      tensor02At_apply_ricciEnd_second_orthonormal
        (I := I) g basis horth RicT RicT c d
  have hRicHeat (c d : Fin n) :
      ricDt c d +
          ((∑ p : Fin n, Ric c p * Ric p d) +
            ∑ p : Fin n, Ric d p * Ric c p) =
        lapRic c d + hamiltonRicciReactionComponent R Ric c d := by
    have hheat := metricRicciTimeDerivativeField_add_ricciEnd_eq_heat_of_orthonormal
      (I := I) g basis (by simpa only [g] using horth) c d
    rw [hRicFirst c d, hRicSecond c d] at hheat
    change ricDt c d + (∑ p : Fin n, Ric c p * Ric p d) +
          (∑ p : Fin n, Ric d p * Ric c p) =
        lapRic c d + hamiltonRicciReactionComponent R Ric c d at hheat
    linear_combination hheat
  have hDrift := inverse_metric_double_trace_drift R Ric hRicSymm a b
  have hDrift' :
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          2 * Ric i j * R a k i b * Ric k j) +
        (∑ i : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          2 * Ric k l * R a k i b * Ric l i) =
      ∑ c : Fin n, ∑ d : Fin n,
        (((∑ p : Fin n, Ric c p * R a p d b) +
              ∑ p : Fin n, Ric d p * R a c p b) * Ric c d +
          R a c d b *
            ((∑ p : Fin n, Ric c p * Ric p d) +
              ∑ p : Fin n, Ric d p * Ric c p)) := by
    simpa only [Finset.mul_sum, mul_assoc] using hDrift
  rw [hDrift']
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← hRmHeat c d, ← hRicHeat c d]
  ring

theorem HamiltonHarnack.hamilton_ricci_components_symm_of_solution
    [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric t).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0) :
    forall i j,
      hamiltonRicciComponentOfSolution (I := I) S t x basis i j =
        hamiltonRicciComponentOfSolution (I := I) S t x basis j i := by
  intro i j
  have hinv := metricInverseInBasis_of_orthonormal
    (I := I) (S.base.metric t) basis horth
  simpa [hamiltonRicciComponentOfSolution] using
    (metricRicciSymm (I := I) (M := M) (S.base.metric t) basis
      (fun p q => if p = q then (1 : Real) else 0) hinv i j)

theorem HamiltonHarnack.hamilton_nabla_ricci_components_symm_of_solution
    [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x)) :
    forall i j k,
      hamiltonNablaRicciComponentOfSolution (I := I) S t x basis i j k =
        hamiltonNablaRicciComponentOfSolution (I := I) S t x basis i k j := by
  intro i j k
  simpa [hamiltonNablaRicciComponentOfSolution] using
    (metricNablaRic_last_two_symm (I := I) (M := M) (S.base.metric t) x
      (basis i) (basis j) (basis k))

private theorem hamilton_raw_ricci_reaction_derivative_components_of_solution
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric t).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0) :
    forall i j k,
      hamiltonNablaRicciTimeComponentOfSolution (I := I) S t x basis i j k -
          covariantDerivativeRoughLaplacianComponents
            (fun e f d (slots : Fin 2 -> Fin n) =>
              hamiltonNabla3RicciComponentOfSolution
                (I := I) S t x basis e f d (slots 0) (slots 1)) i
            (fun q : Fin 2 => if q = 0 then j else k) =
        hamiltonNablaRawRicciReactionComponent
          (hamiltonRmComponentOfSolution (I := I) S t x basis)
          (hamiltonNablaRmComponentOfSolution (I := I) S t x basis)
          (hamiltonRicciComponentOfSolution (I := I) S t x basis)
          (hamiltonNablaRicciComponentOfSolution (I := I) S t x basis) i j k := by
  intro i j k
  have hD3 :
      (fun e f d (slots : Fin 2 -> Fin n) =>
          hamiltonNabla3RicciComponentOfSolution
            (I := I) S t x basis e f d (slots 0) (slots 1)) =
        (fun e f d (slots : Fin 2 -> Fin n) =>
          metricNabla3RicField (I := I) (S.base.metric t) x
            (Fin.cons (basis e)
              (Fin.cons (basis f)
                (Fin.cons (basis d) (fun r => basis (slots r)))))) := by
    funext e f d slots
    simp only [hamiltonNabla3RicciComponentOfSolution]
    congr 1
    funext q
    fin_cases q <;> rfl
  rw [hD3]
  change
    metricNablaRicciTimeDerivativeField (I := I) (S.base.metric t) x
          (vec3 (I := I) (basis i) (basis j) (basis k)) -
        covariantDerivativeRoughLaplacianComponents
          (fun e f d (slots : Fin 2 -> Fin n) =>
            metricNabla3RicField (I := I) (S.base.metric t) x
              (Fin.cons (basis e)
                (Fin.cons (basis f)
                  (Fin.cons (basis d) (fun r => basis (slots r))))))
          i (fun q : Fin 2 => if q = 0 then j else k) =
      hamiltonNablaRawRicciReactionComponent
        (fun p q r s => S.base.rm04 t x
          (vec4 (I := I) (basis p) (basis q) (basis r) (basis s)))
        (fun p q r s u => nablaRm04Field (I := I) S t x
          (vec5 (I := I) (basis p) (basis q) (basis r) (basis s) (basis u)))
        (fun p q => metricRicci (I := I) (M := M) (S.base.metric t) x
          (vec2 (I := I) (basis p) (basis q)))
        (fun p q r => metricNablaRic (I := I) (M := M) (S.base.metric t) x
          (vec3 (I := I) (basis p) (basis q) (basis r))) i j k
  exact hamiltonNablaRawRicciReactionComponent_of_solution
    (I := I) S t x basis horth i j k

private theorem hamiltonP_evolution_components_of_solution
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric (t : Real)).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (a b c : Fin n) :
    hamiltonPHeatComponent
        (hamiltonRicciComponentOfSolution (I := I) S (t : Real) x basis)
        (hamiltonNablaRicciComponentOfSolution (I := I) S (t : Real) x basis)
        (hamiltonNablaRicciTimeComponentOfSolution (I := I) S (t : Real) x basis)
        (hamiltonNabla3RicciComponentOfSolution (I := I) S (t : Real) x basis)
        a b c =
      hamiltonPEvolutionReactionComponent
        (hamiltonRmComponentOfSolution (I := I) S (t : Real) x basis)
        (hamiltonRicciComponentOfSolution (I := I) S (t : Real) x basis)
        (hamiltonNablaRmComponentOfSolution (I := I) S (t : Real) x basis)
        (hamiltonNablaRicciComponentOfSolution (I := I) S (t : Real) x basis)
        a b c := by
  have hcore := hamilton_bianchi_trace_components_of_solution
    (I := I) S (t : Real) x basis horth
  exact hamiltonP_evolution
    (hamiltonRmComponentOfSolution (I := I) S (t : Real) x basis)
    (hamiltonRicciComponentOfSolution (I := I) S (t : Real) x basis)
    (hamiltonNablaRmComponentOfSolution (I := I) S (t : Real) x basis)
    (hamiltonNablaRicciComponentOfSolution (I := I) S (t : Real) x basis)
    (hamiltonNablaRicciTimeComponentOfSolution (I := I) S (t : Real) x basis)
    (hamiltonNabla3RicciComponentOfSolution (I := I) S (t : Real) x basis)
    (hamilton_differentiated_ricci_identity_components_of_solution
      (I := I) S t x basis horth)
    (hamilton_gradient_ricci_identity_components_of_solution
      (I := I) S t x basis horth)
    (hamilton_contracted_curvature_derivative_components_of_solution
      (I := I) S (t : Real) x basis horth)
    (hamilton_rm_components_symm_of_solution (I := I) S t x basis).swap12
    (hamilton_rm_components_symm_of_solution (I := I) S t x basis).swap34
    (hamilton_rm_components_symm_of_solution (I := I) S t x basis).pair
    (hamilton_curvature_ricci_trace_components_of_solution
      (I := I) S t x basis horth)
    (fun d i j k l => hcore.2.1.2.1
      (basis d) (basis j) (basis i) (basis k) (basis l))
    (fun i j k l m => hcore.1
      (basis i) (basis j) (basis k) (basis l) (basis m))
    (hamilton_ricci_components_symm_of_solution
      (I := I) S (t : Real) x basis horth)
    (hamilton_nabla_ricci_components_symm_of_solution
      (I := I) S (t : Real) x basis)
    (hamilton_raw_ricci_reaction_derivative_components_of_solution
      (I := I) S (t : Real) x basis horth) a b c

theorem hamiltonP_evolution_of_ricci_flow
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric (t : Real)).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (a b c : Fin n) :
    hamiltonPHeatComponent
        (fun i j => metricRicci (I := I) (M := M) (S.base.metric (t : Real)) x
          (vec2 (I := I) (basis i) (basis j)))
        (fun i j k => metricNablaRic (I := I) (M := M) (S.base.metric (t : Real)) x
          (vec3 (I := I) (basis i) (basis j) (basis k)))
        (fun i j k => metricNablaRicciTimeDerivativeField
          (I := I) (S.base.metric (t : Real)) x
          (vec3 (I := I) (basis i) (basis j) (basis k)))
        (fun i j k l m => metricNabla3RicField
          (I := I) (S.base.metric (t : Real)) x
          (vec5 (I := I) (basis i) (basis j) (basis k) (basis l) (basis m)))
        a b c =
      hamiltonPEvolutionReactionComponent
        (fun i j k l => S.base.rm04 (t : Real) x
          (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
        (fun i j => metricRicci (I := I) (M := M) (S.base.metric (t : Real)) x
          (vec2 (I := I) (basis i) (basis j)))
        (fun i j k l m => nablaRm04Field (I := I) S (t : Real) x
          (vec5 (I := I) (basis i) (basis j) (basis k) (basis l) (basis m)))
        (fun i j k => metricNablaRic (I := I) (M := M) (S.base.metric (t : Real)) x
          (vec3 (I := I) (basis i) (basis j) (basis k)))
        a b c := by
  change hamiltonPHeatComponent
      (hamiltonRicciComponentOfSolution (I := I) S (t : Real) x basis)
      (hamiltonNablaRicciComponentOfSolution (I := I) S (t : Real) x basis)
      (hamiltonNablaRicciTimeComponentOfSolution (I := I) S (t : Real) x basis)
      (hamiltonNabla3RicciComponentOfSolution (I := I) S (t : Real) x basis)
      a b c =
    hamiltonPEvolutionReactionComponent
      (hamiltonRmComponentOfSolution (I := I) S (t : Real) x basis)
      (hamiltonRicciComponentOfSolution (I := I) S (t : Real) x basis)
      (hamiltonNablaRmComponentOfSolution (I := I) S (t : Real) x basis)
      (hamiltonNablaRicciComponentOfSolution (I := I) S (t : Real) x basis)
      a b c
  exact hamiltonP_evolution_components_of_solution
    (I := I) S t x basis horth a b c

theorem hamiltonP_time_derivative_component_eq_field
    [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric (t : Real)).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (a b c : Fin n) :
    hamiltonPTimeDerivativeComponent
        (fun i j => metricRicci (I := I) (M := M) (S.base.metric (t : Real)) x
          (vec2 (I := I) (basis i) (basis j)))
        (fun i j k => metricNablaRic (I := I) (M := M) (S.base.metric (t : Real)) x
          (vec3 (I := I) (basis i) (basis j) (basis k)))
        (fun i j k => metricNablaRicciTimeDerivativeField
          (I := I) (S.base.metric (t : Real)) x
          (vec3 (I := I) (basis i) (basis j) (basis k))) a b c =
      hamiltonPTimeDerivativeField (I := I) (S.base.metric (t : Real)) x
        (vec3 (I := I) (basis a) (basis b) (basis c)) := by
  rw [hamiltonPTimeDerivativeField_apply_orthonormal
    (I := I) (S.base.metric (t : Real)) basis horth a b c]
  unfold hamiltonPTimeDerivativeComponent
  simp only [ricciFlowConnectionVariationOrthonormal]
  simp_rw [ricciFlowConnectionVariationField_apply]

private theorem hamiltonPHeatField_eq_reaction_of_orthonormal
    [CompleteSpace E] [T2Space M]
    {n : Nat}
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (a b c : Fin n) :
    hamiltonPHeatField (I := I) g x
        (vec3 (I := I) (basis a) (basis b) (basis c)) =
      hamiltonPEvolutionReactionField (I := I) g x
        (vec3 (I := I) (basis a) (basis b) (basis c)) := by
  let D := DifferentialGeometry.Geometry.Curvature.RealTimeInterval.univ 0
  let S : SolutionOn (I := I) (M := M) D := ⟨⟨fun _ => g⟩⟩
  let t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D :=
    ⟨0, Set.mem_univ 0⟩
  rw [← hamiltonPHeatComponent_eq_hamiltonPHeatField_of_orthonormal
      (I := I) g basis horth a b c,
    hamiltonPEvolutionReactionField_apply_orthonormal (I := I) g basis horth]
  have h := hamiltonP_evolution_components_of_solution
    (I := I) S t x basis horth a b c
  unfold hamiltonRmComponentOfSolution hamiltonRicciComponentOfSolution
    hamiltonNablaRmComponentOfSolution hamiltonNablaRicciComponentOfSolution
    hamiltonNablaRicciTimeComponentOfSolution
    hamiltonNabla3RicciComponentOfSolution at h
  unfold SolutionFamily.rm04 at h
  rw [← metricNablaRm04Field_eq_nablaRm04Field (I := I) S (t : Real)] at h
  simpa [S] using h

theorem HamiltonHarnack.hamiltonPHeatField_eq_reaction
    [CompleteSpace E] [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    hamiltonPHeatField (I := I) g =
      hamiltonPEvolutionReactionField (I := I) g := by
  apply DFunLike.ext _ _
  intro x
  obtain ⟨basis, horth⟩ := exists_orthonormal_basis (I := I) g x
  apply ext0S_basis (I := I) basis
  intro slots
  have hslots :
      (fun r : Fin 3 => basis (slots r)) =
        vec3 (I := I) (basis (slots 0)) (basis (slots 1)) (basis (slots 2)) := by
    funext r
    fin_cases r <;> rfl
  rw [component0S_apply, component0S_apply, hslots]
  exact hamiltonPHeatField_eq_reaction_of_orthonormal
    (I := I) g basis horth (slots 0) (slots 1) (slots 2)

private theorem tensor0SAt_apply_ricciEnd_slot_orthonormal
    {s : Nat} {x : M} {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : forall i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (Ric : Tensor02At (I := I) (M := M) x)
    (T : Tensor0SSpace s I x) (slots : Fin s -> Idx) (r : Fin s) :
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

theorem hamiltonP_fixed_heat_component_of_ricci_flow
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
    (a b c : Fin n) :
    let g := S.base.metric (t : Real)
    let derivs := CanonicalSpatialDerivs0S.ofSmoothConnection
      (metricCov (I := I) (M := M) g)
      (metricCov_smooth (I := I) (M := M) g)
      (hamiltonPField (I := I) g)
    let Ric := metricRicci (I := I) (M := M) g x
    let RicEnd := (ricciEndAt (I := I) g Ric).toContinuousLinearMap
    deriv (fun r : Real => hamiltonPField (I := I)
        (S.base.metric r) x
        (vec3 (I := I) (basis a) (basis b) (basis c))) (t : Real) -
        metricTrace0S2TensorInBasis (I := I) basis
          (identityInvMetric (Idx := Fin n)) (derivs.nabla2A x)
          (vec3 (I := I) (basis a) (basis b) (basis c)) +
        covariantEndomorphismAction0S (I := I)
          (hamiltonPField (I := I) g x) RicEnd
          (vec3 (I := I) (basis a) (basis b) (basis c)) =
      hamiltonPEvolutionReactionComponent
        (fun i j k l => S.base.rm04 (t : Real) x
          (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
        (fun i j => metricRicci (I := I) (M := M) g x
          (vec2 (I := I) (basis i) (basis j)))
        (fun i j k l m => nablaRm04Field (I := I) S (t : Real) x
          (vec5 (I := I) (basis i) (basis j) (basis k) (basis l) (basis m)))
        (fun i j k => metricNablaRic (I := I) (M := M) g x
          (vec3 (I := I) (basis i) (basis j) (basis k))) a b c := by
  classical
  dsimp only
  let g := S.base.metric (t : Real)
  let Ric := metricRicci (I := I) (M := M) g x
  let RicEnd := (ricciEndAt (I := I) g Ric).toContinuousLinearMap
  let slots : Fin 3 -> Fin n := ![a, b, c]
  have hslots : (fun i => basis (slots i)) =
      vec3 (I := I) (basis a) (basis b) (basis c) := by
    funext i
    fin_cases i <;> rfl
  have htimeWithin := hamiltonPAt_hasDerivWithinAt_of_ricci_flow
    (I := I) S hS t x (vec3 (I := I) (basis a) (basis b) (basis c))
  have htimeAt := htimeWithin.hasDerivAt (D.regular_mem_nhds t.2)
  have htime :
      deriv (fun r : Real => hamiltonPField (I := I)
          (S.base.metric r) x
          (vec3 (I := I) (basis a) (basis b) (basis c))) (t : Real) =
        hamiltonPTimeDerivativeField (I := I) g x
          (vec3 (I := I) (basis a) (basis b) (basis c)) := by
    rw [show (fun r : Real => hamiltonPField (I := I)
        (S.base.metric r) x
        (vec3 (I := I) (basis a) (basis b) (basis c))) =
      fun r : Real => hamiltonPAt (I := I) (S.base.metric r) x
        (vec3 (I := I) (basis a) (basis b) (basis c)) by
          funext r
          rw [hamiltonPField_apply]]
    exact htimeAt.deriv
  have hsecond :
      (CanonicalSpatialDerivs0S.ofSmoothConnection
          (metricCov (I := I) (M := M) g)
          (metricCov_smooth (I := I) (M := M) g)
          (hamiltonPField (I := I) g)).nabla2A =
        hamiltonNabla2PField (I := I) g := by
    rfl
  have haction :
      covariantEndomorphismAction0S (I := I)
          (hamiltonPField (I := I) g x) RicEnd
          (fun i => basis (slots i)) =
        ricciPActionField (I := I) g x (fun i => basis (slots i)) := by
    rw [covariantEndomorphismAction0S_apply, Fin.sum_univ_three]
    simp only [RicEnd, LinearMap.coe_toContinuousLinearMap']
    simp_rw [tensor0SAt_apply_ricciEnd_slot_orthonormal
      (I := I) g basis horth Ric]
    have hright := congrArg (ricciPActionField (I := I) g x) hslots
    rw [hright, ricciPActionField_apply_orthonormal (I := I) g basis horth]
    have hupdate0 (p : Fin n) :
        Function.update (fun i => basis (slots i)) (0 : Fin 3) (basis p) =
          vec3 (I := I) (basis p) (basis b) (basis c) := by
      funext i
      fin_cases i <;> simp [slots, Function.update, vec3]
    have hupdate1 (p : Fin n) :
        Function.update (fun i => basis (slots i)) (1 : Fin 3) (basis p) =
          vec3 (I := I) (basis a) (basis p) (basis c) := by
      funext i
      fin_cases i <;> simp [slots, Function.update, vec3]
    have hupdate2 (p : Fin n) :
        Function.update (fun i => basis (slots i)) (2 : Fin 3) (basis p) =
          vec3 (I := I) (basis a) (basis b) (basis p) := by
      funext i
      fin_cases i <;> simp [slots, Function.update, vec3]
    simp_rw [hupdate0, hupdate1, hupdate2]
    rfl
  have hrough :
      metricTrace0S2TensorInBasis (I := I) basis
          (identityInvMetric (Idx := Fin n))
          (hamiltonNabla2PField (I := I) g x)
          (vec3 (I := I) (basis a) (basis b) (basis c)) =
        metricTraceFirstTwoField (I := I) (M := M) g
          (hamiltonNabla2PField (I := I) g) x
          (vec3 (I := I) (basis a) (basis b) (basis c)) := by
    rw [metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
      metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis
        (identityInvMetric (Idx := Fin n))
        (metricInverseInBasis_identity_of_orthonormal (I := I) g basis horth)]
    rw [metricTrace0S2TensorInBasis_apply]
  calc
    deriv (fun r : Real => hamiltonPField (I := I)
        (S.base.metric r) x
        (vec3 (I := I) (basis a) (basis b) (basis c))) (t : Real) -
        metricTrace0S2TensorInBasis (I := I) basis
          (identityInvMetric (Idx := Fin n))
          ((CanonicalSpatialDerivs0S.ofSmoothConnection
            (metricCov (I := I) (M := M) g)
            (metricCov_smooth (I := I) (M := M) g)
            (hamiltonPField (I := I) g)).nabla2A x)
          (vec3 (I := I) (basis a) (basis b) (basis c)) +
        covariantEndomorphismAction0S (I := I)
          (hamiltonPField (I := I) g x) RicEnd
          (vec3 (I := I) (basis a) (basis b) (basis c)) =
      hamiltonPHeatField (I := I) g x
        (vec3 (I := I) (basis a) (basis b) (basis c)) := by
          rw [htime, hsecond, hrough, ← hslots, haction, hslots]
          simp only [hamiltonPHeatField, hamiltonPRoughLaplacianField,
            ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.coe_add,
            Pi.add_apply, Tensor0SSpace.sub_apply, Tensor0SSpace.add_apply]
          ring
    _ = hamiltonPHeatComponent
        (fun i j => metricRicci (I := I) (M := M) g x
          (vec2 (I := I) (basis i) (basis j)))
        (fun i j k => metricNablaRic (I := I) (M := M) g x
          (vec3 (I := I) (basis i) (basis j) (basis k)))
        (fun i j k => metricNablaRicciTimeDerivativeField (I := I) g x
          (vec3 (I := I) (basis i) (basis j) (basis k)))
        (fun i j k l m => metricNabla3RicField (I := I) g x
          (vec5 (I := I) (basis i) (basis j) (basis k) (basis l) (basis m)))
        a b c :=
      (hamiltonPHeatComponent_eq_hamiltonPHeatField_of_orthonormal
        (I := I) g basis horth a b c).symm
    _ = _ := hamiltonP_evolution_of_ricci_flow
      (I := I) S t x basis horth a b c

end DifferentialGeometry.PDE.RicciFlow
