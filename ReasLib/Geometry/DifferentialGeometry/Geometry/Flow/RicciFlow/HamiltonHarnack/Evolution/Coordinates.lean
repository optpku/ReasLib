/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Evolution.Fields
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.ReactionBound
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.HeatEquation
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.HamiltonEquation
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Metric.InverseSmooth
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.LeviCivita.Curvature.DifferentiatedSecondBianchi
import ReasLib.Geometry.DifferentialGeometry.Tensor.RSTensor.Coordinates.Variation

/-! # Time derivatives of Hamilton tensors in coordinates -/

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

private theorem hamiltonRicciSquareField_eq_at_basis
    [T2Space M]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (M := M) g x basis gInv)
    (A B : TangentSpace I x) :
    hamiltonRicciSquareField (I := I) g x (vec2 (I := I) A B) =
      hamiltonRicciSquareAt (I := I) g x (vec2 (I := I) A B) := by
  rw [hamiltonRicciSquareField_apply_basis (I := I) g basis gInv hinv,
    hamiltonRicciSquareAt_apply (I := I) g basis gInv hinv]

private theorem hamiltonCurvatureRicciField_eq_at_basis
    [T2Space M]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (M := M) g x basis gInv)
    (A B : TangentSpace I x) :
    hamiltonCurvatureRicciField (I := I) g x (vec2 (I := I) A B) =
      hamiltonCurvatureRicciAt (I := I) g x (vec2 (I := I) A B) := by
  rw [hamiltonCurvatureRicciField_apply_basis (I := I) g basis gInv hinv,
    hamiltonCurvatureRicciAt_apply (I := I) g basis gInv hinv]

private theorem ricciNabla2WMP_eq_metricNabla2Ric
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) :
    ricciNabla2WeakMaximumPrinciple (I := I) S t =
      metricNabla2Ric (I := I) (M := M) (S.base.metric t) := by
  have hW1 : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 (S.family.connection t) (S.ricci t)
      (ricciNablaWeakMaximumPrinciple (I := I) S t) :=
    (ricciSpatialWeakMaximumPrinciple (I := I) S).1 t
  have hM1 : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 (S.family.connection t) (S.ricci t)
      (metricNablaRic (I := I) (M := M) (S.base.metric t)) :=
    metricNabla0S_realizes (S.base.metric (t : Real)) _
  have hFirst : ricciNablaWeakMaximumPrinciple (I := I) S t =
      metricNablaRic (I := I) (M := M) (S.base.metric t) :=
    totalNabla0SRealizes_unique hW1 hM1
  have hW2 : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 3 (S.family.connection t)
      (ricciNablaWeakMaximumPrinciple (I := I) S t) (ricciNabla2WeakMaximumPrinciple (I := I) S t) :=
    (ricciSpatialWeakMaximumPrinciple (I := I) S).2 t
  have hM2 : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 3 (S.family.connection t)
      (metricNablaRic (I := I) (M := M) (S.base.metric t))
      (metricNabla2Ric (I := I) (M := M) (S.base.metric t)) :=
    metricNabla0S_realizes (S.base.metric (t : Real)) _
  rw [hFirst] at hW2
  exact totalNabla0SRealizes_unique hW2 hM2

private theorem hamiltonReactionField_eq_actual
    [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M) :
    ((2 : Real) • hamiltonCurvatureRicciField (I := I) (S.base.metric t) +
        (-2 : Real) • hamiltonRicciSquareField (I := I) (S.base.metric t)) x =
      ricciActualReactAt (I := I) S t x := by
  classical
  let g := S.base.metric t
  let basis := DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtToBasis
    (I := I) x
  let gInv : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E ->
      DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E -> Real :=
    fun i j =>
      DifferentialGeometry.Tensor.Coordinates.inverseMetricFlatModelInChartComponent
        (I := I) g x i j (extChartAt I x x)
  have hinv : MetricInverseInBasis (I := I) (M := M) g x basis gInv := by
    simpa [g, basis, gInv] using
      DifferentialGeometry.Tensor.Coordinates.inverseMetricFlatModelInChart_metricInverseInBasis_center
        (I := I) g x
  have hInv : forall i j, gInv i j = gInv j i :=
    MetricInverseInBasis.symmetric (I := I) (M := M) g x basis gInv hinv
  apply ext0S_basis (I := I) basis
  intro slots
  let a := slots 0
  let b := slots 1
  have hslots : (fun q : Fin 2 => basis (slots q)) =
      vec2 (I := I) (basis a) (basis b) := by
    funext q
    fin_cases q <;> rfl
  have hCurvField := hamiltonCurvatureRicciField_eq_at_basis
    (I := I) g basis gInv hinv (basis a) (basis b)
  have hSquareField := hamiltonRicciSquareField_eq_at_basis
    (I := I) g basis gInv hinv (basis a) (basis b)
  have hCurv := hamiltonCurvatureRicciAt_eq_neg_rm04RicciContractionAt
    (I := I) g basis gInv hinv a b
  have hSquare :
      hamiltonRicciSquareAt (I := I) g x
          (vec2 (I := I) (basis a) (basis b)) =
        DifferentialGeometry.Geometry.Curvature.ricciQuadraticAt
          (I := I) basis gInv (metricRicci (I := I) (M := M) g x) a b := by
    rw [hamiltonRicciSquareAt_apply (I := I) g basis gInv hinv]
    unfold DifferentialGeometry.Geometry.Curvature.ricciQuadraticAt
      DifferentialGeometry.Geometry.Curvature.oneUp02CompAt
    calc
      (∑ i, ∑ j,
          gInv i j *
            (metricRicci (I := I) (M := M) g x
                (vec2 (I := I) (basis a) (basis i)) *
              metricRicci (I := I) (M := M) g x
                (vec2 (I := I) (basis j) (basis b)))) =
        ∑ j, ∑ i,
          gInv i j *
            (metricRicci (I := I) (M := M) g x
                (vec2 (I := I) (basis a) (basis i)) *
              metricRicci (I := I) (M := M) g x
                (vec2 (I := I) (basis j) (basis b))) := by
          rw [Finset.sum_comm]
      _ = ∑ k,
          (∑ p, gInv k p *
              metricRicci (I := I) (M := M) g x
                (vec2 (I := I) (basis a) (basis p))) *
            metricRicci (I := I) (M := M) g x
              (vec2 (I := I) (basis k) (basis b)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hInv p k]
        ring
  have hActual := actualReact_comp (I := I) (M := M) S t x basis gInv
    (by simpa [g] using hinv) a b
  change
    ((2 : Real) • hamiltonCurvatureRicciField (I := I) g +
        (-2 : Real) • hamiltonRicciSquareField (I := I) g) x
        (fun q : Fin 2 => basis (slots q)) =
      ricciActualReactAt (I := I) S t x
        (fun q : Fin 2 => basis (slots q))
  rw [hslots]
  simp only [ContMDiffSection.coe_add, Pi.add_apply,
    ContMDiffSection.coe_smul, Pi.smul_apply, Tensor0SSpace.add_apply,
    Tensor0SSpace.smul_apply, smul_eq_mul]
  rw [hCurvField, hSquareField, hCurv, hSquare]
  have hActual' :
      ricciActualReactAt (I := I) S t x
          (vec2 (I := I) (basis a) (basis b)) =
        (-2 : Real) *
            DifferentialGeometry.Geometry.Curvature.rm04RicciContractionAt
              (I := I) basis (metricRm04 (I := I) (M := M) g x) gInv
              (metricRicci (I := I) (M := M) g x) a b -
          2 * DifferentialGeometry.Geometry.Curvature.ricciQuadraticAt
            (I := I) basis gInv (metricRicci (I := I) (M := M) g x) a b := by
    simpa [g, SolutionOn.ricci, SolutionFamily.ricci, SolutionOn.family,
      SolutionFamily.rm04] using hActual
  rw [hActual']
  ring

theorem HamiltonHarnack.metricRicciTimeDerivativeField_hasDerivWithinAt_of_solution
    [CompleteSpace E] [T2Space M] [I.Boundaryless]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) (v w : TangentSpace I x) :
    HasDerivWithinAt
      (fun s : Real => S.ricci s x (vec2 (I := I) v w))
      (metricRicciTimeDerivativeField (I := I) (S.base.metric (t : Real)) x
        (vec2 (I := I) v w)) D.carrier (t : Real) := by
  have hpair := ricciPairDeriv (I := I) S hS t x v w
  refine hpair.congr_deriv ?_
  have hNabla2 := ricciNabla2WMP_eq_metricNabla2Ric (I := I) S (t : Real)
  have hReaction := hamiltonReactionField_eq_actual (I := I) S (t : Real) x
  have hReactionEval := congrArg
    (fun T : Tensor02At (I := I) (M := M) x => T (vec2 (I := I) v w)) hReaction
  simp only [ContMDiffSection.coe_add, Pi.add_apply,
    ContMDiffSection.coe_smul, Pi.smul_apply, Tensor0SSpace.add_apply,
    Tensor0SSpace.smul_apply, smul_eq_mul] at hReactionEval
  rw [metricRicciTimeDerivativeField]
  simp only [ContMDiffSection.coe_add, Pi.add_apply,
    ContMDiffSection.coe_smul, Pi.smul_apply, Tensor0SSpace.add_apply,
    Tensor0SSpace.smul_apply, smul_eq_mul]
  rw [metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    ← hNabla2]
  change
    metricTraceFirstTwo0SAt (I := I) (S.base.metric (t : Real))
          (ricciNabla2WeakMaximumPrinciple (I := I) S (t : Real) x) (vec2 (I := I) v w) +
        ricciActualReactAt (I := I) S (t : Real) x (vec2 (I := I) v w) =
      metricTraceFirstTwo0SAt (I := I) (S.base.metric (t : Real))
          (ricciNabla2WeakMaximumPrinciple (I := I) S (t : Real) x) (vec2 (I := I) v w) +
        2 * hamiltonCurvatureRicciField (I := I) (S.base.metric (t : Real)) x
          (vec2 (I := I) v w) +
        (-2 : Real) * hamiltonRicciSquareField (I := I) (S.base.metric (t : Real)) x
          (vec2 (I := I) v w)
  linear_combination -hReactionEval

private theorem ricciCompInCoordinateFrame_contMDiffAt
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (x0 : M) (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) (hx : x ∈ coordinateFrameSet (I := I) x0)
    (i j : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E) :
    ContMDiffAt ((modelWithCornersSelf Real Real).prod I)
      (modelWithCornersSelf Real Real) ∞
      (fun p : Real × M =>
        ricciCompInFrame (I := I) S (coordinateFrameAt (I := I) x0)
          p.1 p.2 i j)
      ((t : Real), x) := by
  let frame := coordinateFrameAt (I := I) x0
  have hdomain :
      D.regular ×ˢ coordinateFrameSet (I := I) x0 ∈
        nhds ((t : Real), x) :=
    prod_mem_nhds (D.regular_isOpen.mem_nhds t.2)
      ((coordinateFrameSet_open (I := I) x0).mem_nhds hx)
  have hmetric : ContMDiffAt ((modelWithCornersSelf Real Real).prod I)
      (modelWithCornersSelf Real Real) ∞
      (fun p : Real × M =>
        metricCompInFrame (I := I) S frame p.1 p.2 i j)
      ((t : Real), x) := by
    simpa only [frame] using
      (coordMetricSmooth (I := I) S hS x0 i j).contMDiffAt hdomain
  have hderiv : ContMDiffAt ((modelWithCornersSelf Real Real).prod I)
      (modelWithCornersSelf Real Real) ∞
      (fun p : Real × M =>
        deriv (fun s : Real =>
          metricCompInFrame (I := I) S frame s p.2 i j) p.1)
      ((t : Real), x) := by
    exact DifferentialGeometry.contMDiffAt_partial_deriv_fst hmetric (by simp)
  have hsmooth : ContMDiffAt ((modelWithCornersSelf Real Real).prod I)
      (modelWithCornersSelf Real Real) ∞
      (fun p : Real × M => (-1 / 2 : Real) *
        deriv (fun s : Real =>
          metricCompInFrame (I := I) S frame s p.2 i j) p.1)
      ((t : Real), x) :=
    contMDiffAt_const.mul hderiv
  refine hsmooth.congr_of_eventuallyEq ?_
  filter_upwards [hdomain] with p hp
  have heq :=
    ((metricCompInFrame_hasDerivWithinAt
      (I := I) S hS frame
      (⟨p.1, hp.1⟩ : D.RegularTime) p.2 i j).hasDerivAt
        (D.regular_mem_nhds hp.1)).deriv
  rw [heq]
  ring

private theorem tensor0SField_coordinateFrame_mdiffAt
    {q : Nat}
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) q)
    (x0 x : M) (hx : x ∈ coordinateFrameSet (I := I) x0)
    (slots : Fin q ->
      DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E) :
    MDifferentiableAt I (modelWithCornersSelf Real Real)
      (fun y : M => A y
        (fun r => coordinateFrameAt (I := I) x0 (slots r) y)) x := by
  apply tensor0SField_eval_C1_slots_mdiffAt
  intro r
  exact ((coordinateFrameAt_isLocalFrame (I := I) x0).contMDiffAt
    (coordinateFrameSet_open (I := I) x0) hx (slots r)).of_le (by simp)

private theorem totalNabla0S_apply_coordinateFrame
    [T2Space M]
    {q : Nat}
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) q)
    (nablaA : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (q + 1))
    (hreal : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) q cov A nablaA)
    (x0 : M) (d : CoordinateIdx (𝕜 := Real) E)
    (slots : Fin q -> CoordinateIdx (𝕜 := Real) E) :
    let frame := coordinateFrameAt (I := I) x0
    let hframe := coordinateFrameAt_isLocalFrame_one (I := I) x0
    nablaA x0 (Fin.cons (frame d x0) (fun r => frame (slots r) x0)) =
      mvfderiv (I := I)
          (fun y : M => A y (fun r => frame (slots r) y))
          x0 (frame d x0) -
        ∑ r : Fin q, ∑ p : CoordinateIdx (𝕜 := Real) E,
          christoffelSymbolInFrame cov frame hframe x0 d (slots r) p *
            A x0 (fun s => frame (Function.update slots r p s) x0) := by
  classical
  dsimp only
  let frame := coordinateFrameAt (I := I) x0
  let hframe := coordinateFrameAt_isLocalFrame_one (I := I) x0
  have h := covDerivStepComp_frameComp_eq
    (I := I) cov A nablaA hreal frame hframe
    (coordinateFrameSet_open (I := I) x0)
    (coordinateFrameAt_mem (I := I) x0) (Fin.cons d slots)
  rw [frameTuple_eq_cons] at h
  simp only [Fin.cons_zero, Fin.tail_cons] at h
  have htail : frameTuple (I := I) frame x0 slots =
      (fun r => frame (slots r) x0) := rfl
  rw [htail] at h
  rw [← h]
  simp only [covDerivStepComp, frameComp0S,
    Fin.tail_cons, Fin.cons_zero]
  rfl

private theorem metricNabla0S_three_apply_coordinateFrame
    [CompleteSpace E] [T2Space M]
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (I := I) (M := M) ∞ 3) (x0 : M)
    (d a b c : CoordinateIdx (𝕜 := Real) E) :
    let frame := coordinateFrameAt (I := I) x0
    let hframe := coordinateFrameAt_isLocalFrame_one (I := I) x0
    metricNabla0S g A x0
        (vec4 (frame d x0) (frame a x0) (frame b x0) (frame c x0)) =
      mvfderiv (I := I)
          (fun y : M => A y
            (vec3 (frame a y) (frame b y) (frame c y)))
          x0 (frame d x0) -
        ∑ p : CoordinateIdx (𝕜 := Real) E,
          christoffelSymbolInFrame (metricCov g)
              frame hframe x0 d a p *
            A x0
              (vec3 (frame p x0) (frame b x0) (frame c x0)) -
        ∑ p : CoordinateIdx (𝕜 := Real) E,
          christoffelSymbolInFrame (metricCov g)
              frame hframe x0 d b p *
            A x0
              (vec3 (frame a x0) (frame p x0) (frame c x0)) -
        ∑ p : CoordinateIdx (𝕜 := Real) E,
          christoffelSymbolInFrame (metricCov g)
              frame hframe x0 d c p *
            A x0
              (vec3 (frame a x0) (frame b x0) (frame p x0)) := by
  classical
  dsimp only
  let slots : Fin 3 → CoordinateIdx (𝕜 := Real) E :=
    fun r => if r = 0 then a else if r = 1 then b else c
  have h := totalNabla0S_apply_coordinateFrame
    (I := I) (metricCov g)
    A (metricNabla0S g A)
    (metricNabla0S_realizes g A) x0 d slots
  dsimp only at h
  rw [Fin.sum_univ_three] at h
  have hslot0 : slots 0 = a := by simp [slots]
  have hslot1 : slots 1 = b := by simp [slots]
  have hslot2 : slots 2 = c := by simp [slots]
  have hslots (y : M) :
      (fun r => coordinateFrameAt (I := I) x0 (slots r) y) =
        vec3
          (coordinateFrameAt (I := I) x0 a y)
          (coordinateFrameAt (I := I) x0 b y)
          (coordinateFrameAt (I := I) x0 c y) := by
    funext r
    fin_cases r <;> simp [slots, vec3]
  have hcons :
      Fin.cons (coordinateFrameAt (I := I) x0 d x0)
          (fun r => coordinateFrameAt (I := I) x0 (slots r) x0) =
        vec4
          (coordinateFrameAt (I := I) x0 d x0)
          (coordinateFrameAt (I := I) x0 a x0)
          (coordinateFrameAt (I := I) x0 b x0)
          (coordinateFrameAt (I := I) x0 c x0) := by
    rw [hslots x0]
    funext r
    fin_cases r <;> rfl
  have hupdate0 (p : CoordinateIdx (𝕜 := Real) E) :
      (fun r => coordinateFrameAt (I := I) x0
        (Function.update slots (0 : Fin 3) p r) x0) =
        vec3
          (coordinateFrameAt (I := I) x0 p x0)
          (coordinateFrameAt (I := I) x0 b x0)
          (coordinateFrameAt (I := I) x0 c x0) := by
    funext r
    fin_cases r <;> simp [slots, Function.update, vec3]
  have hupdate1 (p : CoordinateIdx (𝕜 := Real) E) :
      (fun r => coordinateFrameAt (I := I) x0
        (Function.update slots (1 : Fin 3) p r) x0) =
        vec3
          (coordinateFrameAt (I := I) x0 a x0)
          (coordinateFrameAt (I := I) x0 p x0)
          (coordinateFrameAt (I := I) x0 c x0) := by
    funext r
    fin_cases r <;> simp [slots, Function.update, vec3]
  have hupdate2 (p : CoordinateIdx (𝕜 := Real) E) :
      (fun r => coordinateFrameAt (I := I) x0
        (Function.update slots (2 : Fin 3) p r) x0) =
        vec3
          (coordinateFrameAt (I := I) x0 a x0)
          (coordinateFrameAt (I := I) x0 b x0)
          (coordinateFrameAt (I := I) x0 p x0) := by
    funext r
    fin_cases r <;> simp [slots, Function.update, vec3]
  rw [hcons, hslot0, hslot1, hslot2] at h
  simp_rw [hslots, hupdate0, hupdate1, hupdate2] at h
  linear_combination h

private theorem metricRicciTimeDerivativeField_fixedBase
    [I.Boundaryless] [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (x0 : M)
    (i j : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E) :
    FixedBaseExtDerivTimeDerivativeOnRegular
      (I := I) D.carrier D.regular (coordinateFrameSet (I := I) x0)
      (fun s x =>
        ricciCompInFrame (I := I) S (coordinateFrameAt (I := I) x0)
          s x i j)
      (fun t x =>
        metricRicciTimeDerivativeField (I := I) (S.base.metric t) x
          (vec2 (I := I)
            (coordinateFrameAt (I := I) x0 i x)
            (coordinateFrameAt (I := I) x0 j x))) := by
  refine fixedBaseOnRegularityLocal
    (I := I) (timeSet := D.carrier) (regularSet := D.regular)
    (u := coordinateFrameSet (I := I) x0)
    (coordinateFrameSet_open (I := I) x0) D.regular_subset
    (fun {_t} ht => D.regular_mem_nhds ht) ?_ ?_ ?_ ?_
  · intro t ht x hx
    exact (ricciCompInCoordinateFrame_contMDiffAt
      (I := I) S hS x0 ⟨t, ht⟩ x hx i j).of_le
        (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  · intro s _hs x hx
    exact coordRicciMdiff (I := I) S x0 s x hx i j
  · intro t _ht x hx
    let slots : Fin 2 ->
        DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E :=
      fun r => if r = 0 then i else j
    have h := tensor0SField_coordinateFrame_mdiffAt
      (I := I) (metricRicciTimeDerivativeField (I := I) (S.base.metric t))
      x0 x hx slots
    convert h using 1
    funext y
    congr 1
    funext r
    fin_cases r <;> simp [slots, vec2]
  · intro t ht x _hx
    exact metricRicciTimeDerivativeField_hasDerivWithinAt_of_solution
      (I := I) S hS ⟨t, ht⟩ x
        (coordinateFrameAt (I := I) x0 i x)
        (coordinateFrameAt (I := I) x0 j x)

private theorem hamiltonPField_apply_coordinateFrame
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (s : Real) (x0 : M)
    (a b c : CoordinateIdx (𝕜 := Real) E) :
    hamiltonPField (I := I) (S.base.metric s) x0
        (vec3 (I := I)
          (coordinateFrameAt (I := I) x0 a x0)
          (coordinateFrameAt (I := I) x0 b x0)
          (coordinateFrameAt (I := I) x0 c x0)) =
      mvfderiv (I := I)
          (fun y : M => ricciCompInFrame (I := I) S
            (coordinateFrameAt (I := I) x0) s y b c)
          x0 (coordinateFrameAt (I := I) x0 a x0) -
        mvfderiv (I := I)
          (fun y : M => ricciCompInFrame (I := I) S
            (coordinateFrameAt (I := I) x0) s y a c)
          x0 (coordinateFrameAt (I := I) x0 b x0) -
        ∑ p : CoordinateIdx (𝕜 := Real) E,
          christoffelSymbolInFrame
              (S.family.connection s) (coordinateFrameAt (I := I) x0)
              (coordinateFrameAt_isLocalFrame_one (I := I) x0)
              x0 a c p *
            ricciCompInFrame (I := I) S
              (coordinateFrameAt (I := I) x0) s x0 b p +
        ∑ p : CoordinateIdx (𝕜 := Real) E,
          christoffelSymbolInFrame
              (S.family.connection s) (coordinateFrameAt (I := I) x0)
              (coordinateFrameAt_isLocalFrame_one (I := I) x0)
              x0 b c p *
            ricciCompInFrame (I := I) S
              (coordinateFrameAt (I := I) x0) s x0 a p := by
  classical
  let frame := coordinateFrameAt (I := I) x0
  let hframe := coordinateFrameAt_isLocalFrame_one (I := I) x0
  have hx0 : x0 ∈ coordinateFrameSet (I := I) x0 :=
    coordinateFrameAt_mem (I := I) x0
  have hnabla (d i j : CoordinateIdx (𝕜 := Real) E) :
      metricNablaRic (I := I) (M := M) (S.base.metric s) x0
          (vec3 (I := I) (frame d x0) (frame i x0) (frame j x0)) =
        nablaRicComp (I := I) S frame s x0 d i j := by
    simp [frame, metricNablaRic, nablaRicComp,
      SolutionFamily.connection, SolutionFamily.ricci, SolutionOn.ricci,
      SolutionOn.family, metricCov, metricRicci]
  have hcov (d i : CoordinateIdx (𝕜 := Real) E) :
      (S.family.connection s) (frame i) x0 (frame d x0) =
        ∑ p : CoordinateIdx (𝕜 := Real) E,
          christoffelSymbolInFrame (S.family.connection s) frame hframe
              x0 d i p • frame p x0 := by
    exact covariantDerivative_eq_sum_christoffel
      (I := I) (S.family.connection s) frame hframe hx0 d i
  have htf : DifferentialGeometry.Geometry.Connection.IsTorsionFree
      (I := I) (S.family.connection s) := by
    simpa [SolutionFamily.connection, SolutionOn.family, metricCov] using
      DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_isTorsionFree
        (I := I) (S.base.metric s)
  have hgamma (p : CoordinateIdx (𝕜 := Real) E) :
      christoffelSymbolInFrame (S.family.connection s) frame hframe x0 a b p =
        christoffelSymbolInFrame (S.family.connection s) frame hframe x0 b a p := by
    simpa [frame, hframe] using
      DifferentialGeometry.Geometry.Connection.coordinate_christoffel_symm_of_torsionFree
        (I := I) htf x0 a b p
  have hsum (d i j : CoordinateIdx (𝕜 := Real) E) :
      S.ricciAt s x0
          (vec2 (I := I) (frame i x0)
            (∑ p : CoordinateIdx (𝕜 := Real) E,
              christoffelSymbolInFrame (S.family.connection s) frame hframe
                  x0 d j p • frame p x0)) =
        ∑ p : CoordinateIdx (𝕜 := Real) E,
          christoffelSymbolInFrame (S.family.connection s) frame hframe
              x0 d j p *
            ricciCompInFrame (I := I) S frame s x0 i p := by
    let base : Fin 2 -> TangentSpace I x0 :=
      vec2 (I := I) (frame i x0) 0
    have hleft :
        Function.update base (1 : Fin 2)
            (∑ p : CoordinateIdx (𝕜 := Real) E,
              christoffelSymbolInFrame (S.family.connection s) frame hframe
                  x0 d j p • frame p x0) =
          vec2 (I := I) (frame i x0)
            (∑ p : CoordinateIdx (𝕜 := Real) E,
              christoffelSymbolInFrame (S.family.connection s) frame hframe
                  x0 d j p • frame p x0) := by
      funext q
      fin_cases q <;> simp [base, vec2, Function.update]
    rw [← hleft]
    change (S.ricciAt s x0).toMultilinearMap
        (Function.update base (1 : Fin 2)
          (∑ p : CoordinateIdx (𝕜 := Real) E,
            christoffelSymbolInFrame (S.family.connection s) frame hframe
                x0 d j p • frame p x0)) = _
    rw [MultilinearMap.map_update_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [MultilinearMap.map_update_smul]
    change christoffelSymbolInFrame (S.family.connection s) frame hframe
          x0 d j p *
        S.ricciAt s x0 (Function.update base (1 : Fin 2) (frame p x0)) = _
    have hslot :
        Function.update base (1 : Fin 2) (frame p x0) =
          vec2 (I := I) (frame i x0) (frame p x0) := by
      funext q
      fin_cases q <;> simp [base, vec2, Function.update]
    rw [hslot]
    rfl
  rw [hamiltonPField_apply, hamiltonPAt_apply,
    hnabla a b c, hnabla b a c,
    coordNablaReal (I := I) S x0 s a b c,
    coordNablaReal (I := I) S x0 s b a c]
  unfold ricciCovDerivCompInFrame
  rw [hcov a b, hcov a c, hcov b a, hcov b c]
  simp_rw [hgamma]
  rw [hsum a b c, hsum b a c]
  ring

private theorem nablaRicCompInCoordinateFrame_contMDiffAt
    [I.Boundaryless] [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (x0 : M) (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) (hx : x ∈ coordinateFrameSet (I := I) x0)
    (d a b : CoordinateIdx (𝕜 := Real) E) :
    ContMDiffAt ((modelWithCornersSelf Real Real).prod I)
      (modelWithCornersSelf Real Real) 2
      (fun p : Real × M =>
        nablaRicComp (I := I) S (coordinateFrameAt (I := I) x0)
          p.1 p.2 d a b)
      ((t : Real), x) := by
  classical
  let frame := coordinateFrameAt (I := I) x0
  let hframe := coordinateFrameAt_isLocalFrame_one (I := I) x0
  have hricci (i j : CoordinateIdx (𝕜 := Real) E) :
      ContMDiffAt ((modelWithCornersSelf Real Real).prod I)
        (modelWithCornersSelf Real Real) 3
        (fun p : Real × M =>
          ricciCompInFrame (I := I) S frame p.1 p.2 i j)
        ((t : Real), x) := by
    exact (by
      simpa only [frame] using
        (ricciCompInCoordinateFrame_contMDiffAt
          (I := I) S hS x0 t x hx i j).of_le
            (by decide : (3 : WithTop ℕ∞) ≤ ∞))
  have hframeSmooth (i : CoordinateIdx (𝕜 := Real) E) :
      ContMDiffAt I (I.prod (modelWithCornersSelf Real E)) ∞
        (fun y : M =>
          (⟨y, frame i y⟩ : TotalSpace E (TangentSpace I : M → Type _))) x := by
    simpa only [frame] using
      (coordinateFrameAt_isLocalFrame (I := I) x0).contMDiffAt
        (coordinateFrameSet_open (I := I) x0) hx i
  have hpartial (i j : CoordinateIdx (𝕜 := Real) E) :
      ContMDiffAt ((modelWithCornersSelf Real Real).prod I)
        (modelWithCornersSelf Real Real) 2
        (fun p : Real × M =>
          mvfderiv (I := I)
            (fun y : M => ricciCompInFrame (I := I) S frame p.1 y i j)
            p.2 (frame d p.2))
        ((t : Real), x) := by
    refine DifferentialGeometry.contMDiffAt_partial_mvfderiv_apply_two
      (I := I)
      (F := fun p : Real × M =>
        ricciCompInFrame (I := I) S frame p.1 p.2 i j)
      (X := frame d) (t := (t : Real)) (x := x) ?_ ?_
    · exact hricci i j
    · exact hframeSmooth d
  have hgamma (i j k : CoordinateIdx (𝕜 := Real) E) :
      ContMDiffAt ((modelWithCornersSelf Real Real).prod I)
        (modelWithCornersSelf Real Real) 2
        (fun p : Real × M =>
          christoffelSymbolInFrame (S.family.connection p.1) frame hframe
            p.2 i j k)
        ((t : Real), x) := by
    exact (by
      simpa only [frame, hframe] using
        (coordGammaSmoothInf (I := I) S hS x0 t x hx i j k).of_le
          (by decide : (2 : WithTop ℕ∞) ≤ ∞))
  have hfirst :
      ContMDiffAt ((modelWithCornersSelf Real Real).prod I)
        (modelWithCornersSelf Real Real) 2
        (fun p : Real × M =>
          ∑ k : CoordinateIdx (𝕜 := Real) E,
            christoffelSymbolInFrame (S.family.connection p.1) frame hframe
                p.2 d a k *
              ricciCompInFrame (I := I) S frame p.1 p.2 k b)
        ((t : Real), x) := by
    exact ContMDiffAt.sum fun k _ =>
      (hgamma d a k).mul ((hricci k b).of_le (by norm_num))
  have hsecond :
      ContMDiffAt ((modelWithCornersSelf Real Real).prod I)
        (modelWithCornersSelf Real Real) 2
        (fun p : Real × M =>
          ∑ k : CoordinateIdx (𝕜 := Real) E,
            christoffelSymbolInFrame (S.family.connection p.1) frame hframe
                p.2 d b k *
              ricciCompInFrame (I := I) S frame p.1 p.2 a k)
        ((t : Real), x) := by
    exact ContMDiffAt.sum fun k _ =>
      (hgamma d b k).mul ((hricci a k).of_le (by norm_num))
  have hsmooth := ((hpartial a b).sub hfirst).sub hsecond
  refine hsmooth.congr_of_eventuallyEq ?_
  have hbase :
      {p : Real × M | p.2 ∈ coordinateFrameSet (I := I) x0} ∈
        nhds ((t : Real), x) := by
    exact (continuous_snd.tendsto ((t : Real), x)).eventually
      ((coordinateFrameSet_open (I := I) x0).mem_nhds hx)
  filter_upwards [hbase] with p hp
  have hcovA :
      (S.family.connection p.1) (frame a) p.2 (frame d p.2) =
        ∑ k : CoordinateIdx (𝕜 := Real) E,
          christoffelSymbolInFrame (S.family.connection p.1) frame hframe
              p.2 d a k • frame k p.2 := by
    exact covariantDerivative_eq_sum_christoffel
      (I := I) (S.family.connection p.1) frame hframe hp d a
  have hcovB :
      (S.family.connection p.1) (frame b) p.2 (frame d p.2) =
        ∑ k : CoordinateIdx (𝕜 := Real) E,
          christoffelSymbolInFrame (S.family.connection p.1) frame hframe
              p.2 d b k • frame k p.2 := by
    exact covariantDerivative_eq_sum_christoffel
      (I := I) (S.family.connection p.1) frame hframe hp d b
  have hsumFirst :
      S.ricciAt p.1 p.2
          (vec2 (I := I)
            (∑ k : CoordinateIdx (𝕜 := Real) E,
              christoffelSymbolInFrame (S.family.connection p.1) frame hframe
                  p.2 d a k • frame k p.2)
            (frame b p.2)) =
        ∑ k : CoordinateIdx (𝕜 := Real) E,
          christoffelSymbolInFrame (S.family.connection p.1) frame hframe
              p.2 d a k *
            ricciCompInFrame (I := I) S frame p.1 p.2 k b := by
    let base : Fin 2 → TangentSpace I p.2 := vec2 (I := I) 0 (frame b p.2)
    have hleft :
        Function.update base (0 : Fin 2)
            (∑ k : CoordinateIdx (𝕜 := Real) E,
              christoffelSymbolInFrame (S.family.connection p.1) frame hframe
                  p.2 d a k • frame k p.2) =
          vec2 (I := I)
            (∑ k : CoordinateIdx (𝕜 := Real) E,
              christoffelSymbolInFrame (S.family.connection p.1) frame hframe
                  p.2 d a k • frame k p.2)
            (frame b p.2) := by
      funext q
      fin_cases q <;> simp [base, vec2, Function.update]
    rw [← hleft]
    change (S.ricciAt p.1 p.2).toMultilinearMap
        (Function.update base (0 : Fin 2) (∑ k, _ • frame k p.2)) = _
    rw [MultilinearMap.map_update_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MultilinearMap.map_update_smul]
    change christoffelSymbolInFrame (S.family.connection p.1) frame hframe
          p.2 d a k *
        S.ricciAt p.1 p.2
          (Function.update base (0 : Fin 2) (frame k p.2)) = _
    have hslot :
        Function.update base (0 : Fin 2) (frame k p.2) =
          vec2 (I := I) (frame k p.2) (frame b p.2) := by
      funext q
      fin_cases q <;> simp [base, vec2, Function.update]
    rw [hslot]
    rfl
  have hsumSecond :
      S.ricciAt p.1 p.2
          (vec2 (I := I) (frame a p.2)
            (∑ k : CoordinateIdx (𝕜 := Real) E,
              christoffelSymbolInFrame (S.family.connection p.1) frame hframe
                  p.2 d b k • frame k p.2)) =
        ∑ k : CoordinateIdx (𝕜 := Real) E,
          christoffelSymbolInFrame (S.family.connection p.1) frame hframe
              p.2 d b k *
            ricciCompInFrame (I := I) S frame p.1 p.2 a k := by
    let base : Fin 2 → TangentSpace I p.2 := vec2 (I := I) (frame a p.2) 0
    have hleft :
        Function.update base (1 : Fin 2)
            (∑ k : CoordinateIdx (𝕜 := Real) E,
              christoffelSymbolInFrame (S.family.connection p.1) frame hframe
                  p.2 d b k • frame k p.2) =
          vec2 (I := I) (frame a p.2)
            (∑ k : CoordinateIdx (𝕜 := Real) E,
              christoffelSymbolInFrame (S.family.connection p.1) frame hframe
                  p.2 d b k • frame k p.2) := by
      funext q
      fin_cases q <;> simp [base, vec2, Function.update]
    rw [← hleft]
    change (S.ricciAt p.1 p.2).toMultilinearMap
        (Function.update base (1 : Fin 2) (∑ k, _ • frame k p.2)) = _
    rw [MultilinearMap.map_update_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MultilinearMap.map_update_smul]
    change christoffelSymbolInFrame (S.family.connection p.1) frame hframe
          p.2 d b k *
        S.ricciAt p.1 p.2
          (Function.update base (1 : Fin 2) (frame k p.2)) = _
    have hslot :
        Function.update base (1 : Fin 2) (frame k p.2) =
          vec2 (I := I) (frame a p.2) (frame k p.2) := by
      funext q
      fin_cases q <;> simp [base, vec2, Function.update]
    rw [hslot]
    rfl
  rw [(coordNablaRealOn (I := I) S x0) p.1 p.2 hp d a b]
  unfold ricciCovDerivCompInFrame
  rw [hcovA, hcovB, hsumFirst, hsumSecond]

private theorem hamiltonPCompInCoordinateFrame_contMDiffAt
    [I.Boundaryless] [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (x0 : M) (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) (hx : x ∈ coordinateFrameSet (I := I) x0)
    (a b c : CoordinateIdx (𝕜 := Real) E) :
    ContMDiffAt ((modelWithCornersSelf Real Real).prod I)
      (modelWithCornersSelf Real Real) 2
      (fun p : Real × M =>
        hamiltonPField (I := I) (S.base.metric p.1) p.2
          (vec3 (I := I)
            (coordinateFrameAt (I := I) x0 a p.2)
            (coordinateFrameAt (I := I) x0 b p.2)
            (coordinateFrameAt (I := I) x0 c p.2)))
      ((t : Real), x) := by
  have hsmooth :=
    (nablaRicCompInCoordinateFrame_contMDiffAt
      (I := I) S hS x0 t x hx a b c).sub
      (nablaRicCompInCoordinateFrame_contMDiffAt
        (I := I) S hS x0 t x hx b a c)
  simpa [hamiltonPField_apply, hamiltonPAt_apply, metricNablaRic,
    nablaRicComp, SolutionFamily.connection, SolutionFamily.ricci,
    SolutionOn.ricci, SolutionOn.family, metricCov, metricRicci] using hsmooth

private theorem hamiltonPField_hasDerivWithinAt_coordinateFrame_raw
    [I.Boundaryless] [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x0 : M) (a b c : CoordinateIdx (𝕜 := Real) E) :
    let frame := coordinateFrameAt (I := I) x0
    let ricciDt := fun i j =>
      metricRicciTimeDerivativeField (I := I) (S.base.metric (t : Real)) x0
        (vec2 (I := I) (frame i x0) (frame j x0))
    let partialRicciDt := fun d i j =>
      mvfderiv (I := I)
        (fun y : M =>
          metricRicciTimeDerivativeField (I := I) (S.base.metric (t : Real)) y
            (vec2 (I := I) (frame i y) (frame j y)))
        x0 (frame d x0)
    let gammaDt := christoffelEvolutionRHSInFrame
      (M := M) (coordInv (I := I) S x0)
      (nablaRicComp (I := I) S frame) (t : Real) x0
    HasDerivWithinAt
      (fun s : Real =>
        hamiltonPField (I := I) (S.base.metric s) x0
          (vec3 (I := I) (frame a x0) (frame b x0) (frame c x0)))
      (partialRicciDt a b c - partialRicciDt b a c -
          ∑ p : CoordinateIdx (𝕜 := Real) E,
            (gammaDt a c p *
                ricciCompInFrame (I := I) S frame (t : Real) x0 b p +
              christoffelSymbolInFrame
                  (S.family.connection (t : Real)) frame
                  (coordinateFrameAt_isLocalFrame_one (I := I) x0)
                  x0 a c p * ricciDt b p) +
        ∑ p : CoordinateIdx (𝕜 := Real) E,
          (gammaDt b c p *
              ricciCompInFrame (I := I) S frame (t : Real) x0 a p +
            christoffelSymbolInFrame
                (S.family.connection (t : Real)) frame
                (coordinateFrameAt_isLocalFrame_one (I := I) x0)
                x0 b c p * ricciDt a p))
      D.carrier (t : Real) := by
  classical
  dsimp only
  let frame := coordinateFrameAt (I := I) x0
  let hframe := coordinateFrameAt_isLocalFrame_one (I := I) x0
  have hx0 : x0 ∈ coordinateFrameSet (I := I) x0 :=
    coordinateFrameAt_mem (I := I) x0
  have hpartial (d i j : CoordinateIdx (𝕜 := Real) E) :
      HasDerivWithinAt
        (fun s : Real =>
          mvfderiv (I := I)
            (fun y : M => ricciCompInFrame (I := I) S frame s y i j)
            x0 (frame d x0))
        (mvfderiv (I := I)
          (fun y : M =>
            metricRicciTimeDerivativeField (I := I) (S.base.metric (t : Real)) y
              (vec2 (I := I) (frame i y) (frame j y)))
          x0 (frame d x0))
        D.carrier (t : Real) := by
    exact fixedBaseExtDerivTimeDerivativeOnRegular_apply
      (I := I) (h := metricRicciTimeDerivativeField_fixedBase
        (I := I) S hS x0 i j)
      (t := (t : Real)) t.2 (x := x0) hx0 (frame d x0)
  have hricci (i j : CoordinateIdx (𝕜 := Real) E) :
      HasDerivWithinAt
        (fun s : Real =>
          ricciCompInFrame (I := I) S frame s x0 i j)
        (metricRicciTimeDerivativeField (I := I) (S.base.metric (t : Real)) x0
          (vec2 (I := I) (frame i x0) (frame j x0)))
        D.carrier (t : Real) := by
    simpa [frame, ricciCompInFrame] using
      metricRicciTimeDerivativeField_hasDerivWithinAt_of_solution
        (I := I) S hS t x0 (frame i x0) (frame j x0)
  have hmetric := coordMetricMix (I := I) S hS x0
    (coordMetricDeriv (I := I) S hS x0)
  have hgamma (i j p : CoordinateIdx (𝕜 := Real) E) :
      HasDerivWithinAt
        (fun s : Real =>
          christoffelSymbolInFrame (S.family.connection s) frame hframe
            x0 i j p)
        (christoffelEvolutionRHSInFrame
          (M := M) (coordInv (I := I) S x0)
          (nablaRicComp (I := I) S frame)
          (t : Real) x0 i j p)
        D.carrier (t : Real) := by
    simpa [frame, hframe] using
      coordGammaEvolution (I := I) S hS x0 hmetric t x0 hx0 i j p
  have hfirst := (hpartial a b c).sub (hpartial b a c)
  have hprodFirst := HasDerivWithinAt.fun_sum
    (u := Finset.univ) (fun p _ => (hgamma a c p).mul (hricci b p))
  have hprodSecond := HasDerivWithinAt.fun_sum
    (u := Finset.univ) (fun p _ => (hgamma b c p).mul (hricci a p))
  have hraw := (hfirst.sub hprodFirst).add hprodSecond
  refine hraw.congr ?_ ?_
  · intro s _hs
    exact hamiltonPField_apply_coordinateFrame (I := I) S s x0 a b c
  · exact hamiltonPField_apply_coordinateFrame (I := I) S (t : Real) x0 a b c

private theorem metricNablaRicciTimeDerivativeField_apply_coordinateFrame
    [CompleteSpace E] [T2Space M]
    (g : SmoothRiemannianMetric I M) (x0 : M)
    (d i j : CoordinateIdx (𝕜 := Real) E) :
    metricNablaRicciTimeDerivativeField (I := I) g x0
        (vec3 (I := I)
          (coordinateFrameAt (I := I) x0 d x0)
          (coordinateFrameAt (I := I) x0 i x0)
          (coordinateFrameAt (I := I) x0 j x0)) =
      mvfderiv (I := I)
          (fun y : M =>
            metricRicciTimeDerivativeField (I := I) g y
              (vec2 (I := I)
                (coordinateFrameAt (I := I) x0 i y)
                (coordinateFrameAt (I := I) x0 j y)))
          x0 (coordinateFrameAt (I := I) x0 d x0) -
        ∑ p : CoordinateIdx (𝕜 := Real) E,
          christoffelSymbolInFrame
              (metricCov (I := I) (M := M) g)
              (coordinateFrameAt (I := I) x0)
              (coordinateFrameAt_isLocalFrame_one (I := I) x0)
              x0 d i p *
            metricRicciTimeDerivativeField (I := I) g x0
              (vec2 (I := I)
                (coordinateFrameAt (I := I) x0 p x0)
                (coordinateFrameAt (I := I) x0 j x0)) -
        ∑ p : CoordinateIdx (𝕜 := Real) E,
          christoffelSymbolInFrame
              (metricCov (I := I) (M := M) g)
              (coordinateFrameAt (I := I) x0)
              (coordinateFrameAt_isLocalFrame_one (I := I) x0)
              x0 d j p *
            metricRicciTimeDerivativeField (I := I) g x0
              (vec2 (I := I)
                (coordinateFrameAt (I := I) x0 i x0)
                (coordinateFrameAt (I := I) x0 p x0)) := by
  classical
  let cov := metricCov (I := I) (M := M) g
  let A := metricRicciTimeDerivativeField (I := I) g
  let nablaA := metricNablaRicciTimeDerivativeField (I := I) g
  let frame := coordinateFrameAt (I := I) x0
  let hframe := coordinateFrameAt_isLocalFrame_one (I := I) x0
  let n : Fin 3 -> CoordinateIdx (𝕜 := Real) E :=
    Fin.cons d (Fin.cons i (fun _ => j))
  have hreal : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 cov A nablaA :=
    metricNabla0S_realizes g _
  have h := covDerivStepComp_frameComp_eq
    (I := I) cov A nablaA hreal frame hframe
    (coordinateFrameSet_open (I := I) x0)
    (coordinateFrameAt_mem (I := I) x0) n
  have hn : frameTuple (I := I) frame x0 n =
      vec3 (I := I) (frame d x0) (frame i x0) (frame j x0) := by
    funext q
    fin_cases q <;> rfl
  have htail (y : M) :
      frameTuple (I := I) frame y (Fin.tail n) =
        vec2 (I := I) (frame i y) (frame j y) := by
    funext q
    fin_cases q <;> rfl
  have hupdateFirst (p : CoordinateIdx (𝕜 := Real) E) :
      frameTuple (I := I) frame x0
          (Function.update (Fin.tail n) (0 : Fin 2) p) =
        vec2 (I := I) (frame p x0) (frame j x0) := by
    funext q
    fin_cases q <;> simp [frameTuple, n, Function.update, vec2]
  have hupdateSecond (p : CoordinateIdx (𝕜 := Real) E) :
      frameTuple (I := I) frame x0
          (Function.update (Fin.tail n) (1 : Fin 2) p) =
        vec2 (I := I) (frame i x0) (frame p x0) := by
    funext q
    fin_cases q <;> simp [frameTuple, n, Function.update, vec2]
  have hn0 : n 0 = d := rfl
  have htail0 : Fin.tail n 0 = i := rfl
  have htail1 : Fin.tail n 1 = j := rfl
  rw [← hn, ← h]
  simp only [covDerivStepComp, frameDirectionalDerivatives, frameComp0S,
    Fin.sum_univ_two]
  simp only [htail, hupdateFirst, hupdateSecond]
  simp only [cov, A, frame, hn0, htail0, htail1]
  ring

private theorem christoffelEvolutionRHSInFrame_eq_connectionVariationField
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (s : Real) (x0 : M)
    (i j p : CoordinateIdx (𝕜 := Real) E) :
    christoffelEvolutionRHSInFrame
        (M := M) (coordInv (I := I) S x0)
        (nablaRicComp (I := I) S (coordinateFrameAt (I := I) x0))
        s x0 i j p =
      ∑ q : CoordinateIdx (𝕜 := Real) E,
        coordInv (I := I) S x0 s x0 p q *
          ricciFlowConnectionVariationField (I := I) (S.base.metric s) x0
            (vec3 (I := I)
              (coordinateFrameAt (I := I) x0 i x0)
              (coordinateFrameAt (I := I) x0 j x0)
              (coordinateFrameAt (I := I) x0 q x0)) := by
  classical
  let frame := coordinateFrameAt (I := I) x0
  have hnabla (d a b : CoordinateIdx (𝕜 := Real) E) :
      nablaRicComp (I := I) S frame s x0 d a b =
        metricNablaRic (I := I) (M := M) (S.base.metric s) x0
          (vec3 (I := I) (frame d x0) (frame a x0) (frame b x0)) := by
    simp [frame, metricNablaRic, nablaRicComp,
      SolutionFamily.connection, SolutionFamily.ricci, SolutionOn.ricci,
      SolutionOn.family, metricCov, metricRicci]
  unfold christoffelEvolutionRHSInFrame christoffelVariationLoweredRHSInFrame
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [ricciFlowConnectionVariationField_apply]
  rw [hnabla i j q, hnabla j i q, hnabla q i j]

private theorem christoffelEvolutionRHSInFrame_ricci_contraction
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (s : Real) (x0 : M)
    (i j k : CoordinateIdx (𝕜 := Real) E) :
    let frame := coordinateFrameAt (I := I) x0
    let basis := coordinateFrameAtToBasis (I := I) x0
    let gInv := fun p q => coordInv (I := I) S x0 s x0 p q
    (∑ p : CoordinateIdx (𝕜 := Real) E,
        christoffelEvolutionRHSInFrame
            (M := M) (coordInv (I := I) S x0)
            (nablaRicComp (I := I) S frame) s x0 i j p *
          ricciCompInFrame (I := I) S frame s x0 k p) =
      ∑ p : CoordinateIdx (𝕜 := Real) E,
        ∑ q : CoordinateIdx (𝕜 := Real) E,
          gInv p q *
            (ricciFlowConnectionVariationField (I := I) (S.base.metric s) x0
                (vec3 (I := I) (basis i) (basis j) (basis p)) *
              metricRicci (I := I) (M := M) (S.base.metric s) x0
                (vec2 (I := I) (basis q) (basis k))) := by
  classical
  dsimp only
  let frame := coordinateFrameAt (I := I) x0
  let basis := coordinateFrameAtToBasis (I := I) x0
  let gInv := fun p q => coordInv (I := I) S x0 s x0 p q
  have hbasis (p : CoordinateIdx (𝕜 := Real) E) :
      basis p = frame p x0 := by
    exact coordinateFrameAt_toBasis_apply (I := I) x0 p
  have hinv : MetricInverseInBasis
      (I := I) (M := M) (S.base.metric s) x0 basis gInv := by
    simpa [basis, gInv, SolutionOn.family] using coordInvReal (I := I) S x0 s
  have hInv (p q : CoordinateIdx (𝕜 := Real) E) :
      gInv p q = gInv q p :=
    MetricInverseInBasis.symmetric (I := I) (M := M) (S.base.metric s) x0 basis gInv hinv p q
  have hRicciComp (p q : CoordinateIdx (𝕜 := Real) E) :
      ricciCompInFrame (I := I) S frame s x0 p q =
        metricRicci (I := I) (M := M) (S.base.metric s) x0
          (vec2 (I := I) (basis p) (basis q)) := by
    change S.ricciAt s x0
        (vec2 (I := I) (frame p x0) (frame q x0)) =
      metricRicci (I := I) (M := M) (S.base.metric s) x0
        (vec2 (I := I) (basis p) (basis q))
    rw [hbasis p, hbasis q, SolutionOn.ricciAt_eq]
    rfl
  have hRic (p q : CoordinateIdx (𝕜 := Real) E) :
      metricRicci (I := I) (M := M) (S.base.metric s) x0
          (vec2 (I := I) (basis p) (basis q)) =
        metricRicci (I := I) (M := M) (S.base.metric s) x0
          (vec2 (I := I) (basis q) (basis p)) :=
    metricRicciAt_symm (I := I) (M := M) (S.base.metric s) x0
      (basis p) (basis q)
  simp_rw [christoffelEvolutionRHSInFrame_eq_connectionVariationField
    (I := I) S s x0]
  calc
    (∑ p : CoordinateIdx (𝕜 := Real) E,
        (∑ q : CoordinateIdx (𝕜 := Real) E,
          gInv p q *
            ricciFlowConnectionVariationField (I := I) (S.base.metric s) x0
              (vec3 (I := I) (frame i x0) (frame j x0) (frame q x0))) *
          ricciCompInFrame (I := I) S frame s x0 k p) =
      ∑ p : CoordinateIdx (𝕜 := Real) E,
        ∑ q : CoordinateIdx (𝕜 := Real) E,
          gInv p q *
            ricciFlowConnectionVariationField (I := I) (S.base.metric s) x0
              (vec3 (I := I) (basis i) (basis j) (basis q)) *
            metricRicci (I := I) (M := M) (S.base.metric s) x0
              (vec2 (I := I) (basis k) (basis p)) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [hRicciComp k p]
        simp only [hbasis]
    _ = ∑ q : CoordinateIdx (𝕜 := Real) E,
        ∑ p : CoordinateIdx (𝕜 := Real) E,
          gInv p q *
            ricciFlowConnectionVariationField (I := I) (S.base.metric s) x0
              (vec3 (I := I) (basis i) (basis j) (basis q)) *
            metricRicci (I := I) (M := M) (S.base.metric s) x0
              (vec2 (I := I) (basis k) (basis p)) := by
        rw [Finset.sum_comm]
    _ = ∑ p : CoordinateIdx (𝕜 := Real) E,
        ∑ q : CoordinateIdx (𝕜 := Real) E,
          gInv p q *
            (ricciFlowConnectionVariationField (I := I) (S.base.metric s) x0
                (vec3 (I := I) (basis i) (basis j) (basis p)) *
              metricRicci (I := I) (M := M) (S.base.metric s) x0
                (vec2 (I := I) (basis q) (basis k))) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [hInv q p, hRic k q]
        ring

private theorem hamiltonPTimeDerivativeField_apply_coordinateFrame
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (s : Real) (x0 : M)
    (a b c : CoordinateIdx (𝕜 := Real) E) :
    let frame := coordinateFrameAt (I := I) x0
    let ricciDt := fun i j =>
      metricRicciTimeDerivativeField (I := I) (S.base.metric s) x0
        (vec2 (I := I) (frame i x0) (frame j x0))
    let partialRicciDt := fun d i j =>
      mvfderiv (I := I)
        (fun y : M =>
          metricRicciTimeDerivativeField (I := I) (S.base.metric s) y
            (vec2 (I := I) (frame i y) (frame j y)))
        x0 (frame d x0)
    let gammaDt := christoffelEvolutionRHSInFrame
      (M := M) (coordInv (I := I) S x0)
      (nablaRicComp (I := I) S frame) s x0
    hamiltonPTimeDerivativeField (I := I) (S.base.metric s) x0
        (vec3 (I := I) (frame a x0) (frame b x0) (frame c x0)) =
      partialRicciDt a b c - partialRicciDt b a c -
          ∑ p : CoordinateIdx (𝕜 := Real) E,
            (gammaDt a c p *
                ricciCompInFrame (I := I) S frame s x0 b p +
              christoffelSymbolInFrame
                  (S.family.connection s) frame
                  (coordinateFrameAt_isLocalFrame_one (I := I) x0)
                  x0 a c p * ricciDt b p) +
        ∑ p : CoordinateIdx (𝕜 := Real) E,
          (gammaDt b c p *
              ricciCompInFrame (I := I) S frame s x0 a p +
            christoffelSymbolInFrame
                (S.family.connection s) frame
                (coordinateFrameAt_isLocalFrame_one (I := I) x0)
                x0 b c p * ricciDt a p) := by
  classical
  dsimp only
  let frame := coordinateFrameAt (I := I) x0
  let basis := coordinateFrameAtToBasis (I := I) x0
  let gInv := fun p q => coordInv (I := I) S x0 s x0 p q
  have hinv : MetricInverseInBasis
      (I := I) (M := M) (S.base.metric s) x0 basis gInv := by
    simpa [basis, gInv, SolutionOn.family] using coordInvReal (I := I) S x0 s
  have hfirst :
      (∑ p : CoordinateIdx (𝕜 := Real) E,
          christoffelEvolutionRHSInFrame
                (M := M) (coordInv (I := I) S x0)
                (nablaRicComp (I := I) S frame) s x0 a c p *
            ricciCompInFrame (I := I) S frame s x0 b p) =
        connectionVariationRicciFirstField (I := I) (S.base.metric s) x0
          (vec3 (I := I) (frame a x0) (frame b x0) (frame c x0)) := by
    rw [christoffelEvolutionRHSInFrame_ricci_contraction
      (I := I) S s x0 a c b]
    rw [connectionVariationRicciFirstField_apply_basis
      (I := I) (S.base.metric s) basis gInv hinv]
    simp only [frame, basis, gInv, coordinateFrameAt_toBasis_apply]
  have hsecond :
      (∑ p : CoordinateIdx (𝕜 := Real) E,
          christoffelEvolutionRHSInFrame
                (M := M) (coordInv (I := I) S x0)
                (nablaRicComp (I := I) S frame) s x0 b c p *
            ricciCompInFrame (I := I) S frame s x0 a p) =
        connectionVariationRicciSecondField (I := I) (S.base.metric s) x0
          (vec3 (I := I) (frame a x0) (frame b x0) (frame c x0)) := by
    rw [christoffelEvolutionRHSInFrame_ricci_contraction
      (I := I) S s x0 b c a]
    rw [connectionVariationRicciSecondField_apply_basis
      (I := I) (S.base.metric s) basis gInv hinv]
    simp only [frame, basis, gInv, coordinateFrameAt_toBasis_apply]
  have htf : DifferentialGeometry.Geometry.Connection.IsTorsionFree
      (I := I) (metricCov (I := I) (M := M) (S.base.metric s)) := by
    exact
      DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric_isTorsionFree
        (I := I) (S.base.metric s)
  have hgamma (p : CoordinateIdx (𝕜 := Real) E) :
      christoffelSymbolInFrame
          (metricCov (I := I) (M := M) (S.base.metric s)) frame
          (coordinateFrameAt_isLocalFrame_one (I := I) x0) x0 a b p =
        christoffelSymbolInFrame
          (metricCov (I := I) (M := M) (S.base.metric s)) frame
          (coordinateFrameAt_isLocalFrame_one (I := I) x0) x0 b a p := by
    simpa [frame] using
      DifferentialGeometry.Geometry.Connection.coordinate_christoffel_symm_of_torsionFree
        (I := I) htf x0 a b p
  have hgammaSum :
      (∑ p : CoordinateIdx (𝕜 := Real) E,
          christoffelSymbolInFrame
              (metricCov (I := I) (M := M) (S.base.metric s)) frame
              (coordinateFrameAt_isLocalFrame_one (I := I) x0) x0 a b p *
            metricRicciTimeDerivativeField (I := I) (S.base.metric s) x0
              (vec2 (I := I) (frame p x0) (frame c x0))) =
        ∑ p : CoordinateIdx (𝕜 := Real) E,
          christoffelSymbolInFrame
              (metricCov (I := I) (M := M) (S.base.metric s)) frame
              (coordinateFrameAt_isLocalFrame_one (I := I) x0) x0 b a p *
            metricRicciTimeDerivativeField (I := I) (S.base.metric s) x0
              (vec2 (I := I) (frame p x0) (frame c x0)) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hgamma p]
  rw [hamiltonPTimeDerivativeField]
  simp only [ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.coe_sub,
    Pi.sub_apply, Tensor0SSpace.add_apply, Tensor0SSpace.sub_apply,
    Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
  have hswap :
      (fun q => vec3 (I := I) (frame a x0) (frame b x0) (frame c x0)
        ((Equiv.swap (0 : Fin 3) 1) q)) =
        vec3 (I := I) (frame b x0) (frame a x0) (frame c x0) := by
    funext q
    fin_cases q <;> rfl
  rw [hswap,
    metricNablaRicciTimeDerivativeField_apply_coordinateFrame
      (I := I) (S.base.metric s) x0 a b c,
    metricNablaRicciTimeDerivativeField_apply_coordinateFrame
      (I := I) (S.base.metric s) x0 b a c,
    ← hfirst, ← hsecond]
  simp only [SolutionFamily.connection, SolutionOn.family]
  simp only [frame, metricCov] at hgammaSum ⊢
  rw [hgammaSum]
  simp only [Finset.sum_add_distrib]
  ring

private theorem hamiltonPField_hasDerivWithinAt_coordinateFrame
    [I.Boundaryless] [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x0 : M) (a b c : CoordinateIdx (𝕜 := Real) E) :
    HasDerivWithinAt
      (fun s : Real =>
        hamiltonPField (I := I) (S.base.metric s) x0
          (vec3 (I := I)
            (coordinateFrameAt (I := I) x0 a x0)
            (coordinateFrameAt (I := I) x0 b x0)
            (coordinateFrameAt (I := I) x0 c x0)))
      (hamiltonPTimeDerivativeField (I := I) (S.base.metric (t : Real)) x0
        (vec3 (I := I)
          (coordinateFrameAt (I := I) x0 a x0)
          (coordinateFrameAt (I := I) x0 b x0)
          (coordinateFrameAt (I := I) x0 c x0)))
      D.carrier (t : Real) := by
  have hraw := hamiltonPField_hasDerivWithinAt_coordinateFrame_raw
    (I := I) S hS t x0 a b c
  exact hraw.congr_deriv
    (hamiltonPTimeDerivativeField_apply_coordinateFrame
      (I := I) S (t : Real) x0 a b c).symm

private theorem hamiltonPField_hasDerivWithinAt_of_solution
    [I.Boundaryless] [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x0 : M) (v : Fin 3 → TangentSpace I x0) :
    HasDerivWithinAt
      (fun s : Real => hamiltonPField (I := I) (S.base.metric s) x0 v)
      (hamiltonPTimeDerivativeField (I := I) (S.base.metric (t : Real)) x0 v)
      D.carrier (t : Real) := by
  refine tensor0S_eval_hasDerivWithinAt_of_components (coordinateFrameAtToBasis (I := I) x0)
    (fun s => hamiltonPField (S.base.metric s) x0)
    (hamiltonPTimeDerivativeField (S.base.metric (t : Real)) x0) ?_ v
  intro m
  let frame := coordinateFrameAt (I := I) x0
  have hvec : (fun q => (coordinateFrameAtToBasis (I := I) x0) (m q)) =
      vec3 (frame (m 0) x0) (frame (m 1) x0) (frame (m 2) x0) := by
    funext q
    rw [coordinateFrameAt_toBasis_apply]
    fin_cases q <;> rfl
  rw [hvec]
  exact hamiltonPField_hasDerivWithinAt_coordinateFrame S hS t x0 (m 0) (m 1) (m 2)

theorem hamiltonPAt_hasDerivWithinAt_of_ricci_flow
    [I.Boundaryless] [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) (v : Fin 3 -> TangentSpace I x) :
    HasDerivWithinAt
      (fun s : Real => hamiltonPAt (I := I) (S.base.metric s) x v)
      (hamiltonPTimeDerivativeField (I := I) (S.base.metric (t : Real)) x v)
      D.carrier (t : Real) := by
  simpa only [hamiltonPField_apply] using
    hamiltonPField_hasDerivWithinAt_of_solution (I := I) S hS t x v

private theorem hamiltonPTimeDerivativeField_fixedBase
    [I.Boundaryless] [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (x0 : M) (a b c : CoordinateIdx (𝕜 := Real) E) :
    FixedBaseExtDerivTimeDerivativeOnRegular
      (I := I) D.carrier D.regular (coordinateFrameSet (I := I) x0)
      (fun s x =>
        hamiltonPField (I := I) (S.base.metric s) x
          (vec3 (I := I)
            (coordinateFrameAt (I := I) x0 a x)
            (coordinateFrameAt (I := I) x0 b x)
            (coordinateFrameAt (I := I) x0 c x)))
      (fun t x =>
        hamiltonPTimeDerivativeField (I := I) (S.base.metric t) x
          (vec3 (I := I)
            (coordinateFrameAt (I := I) x0 a x)
            (coordinateFrameAt (I := I) x0 b x)
            (coordinateFrameAt (I := I) x0 c x))) := by
  let slots : Fin 3 -> CoordinateIdx (𝕜 := Real) E :=
    fun r => if r = 0 then a else if r = 1 then b else c
  refine fixedBaseOnRegularityLocal
    (I := I) (timeSet := D.carrier) (regularSet := D.regular)
    (u := coordinateFrameSet (I := I) x0)
    (coordinateFrameSet_open (I := I) x0) D.regular_subset
    (fun {_t} ht => D.regular_mem_nhds ht) ?_ ?_ ?_ ?_
  · intro t ht x hx
    exact hamiltonPCompInCoordinateFrame_contMDiffAt
      (I := I) S hS x0 ⟨t, ht⟩ x hx a b c
  · intro s _hs x hx
    have h := tensor0SField_coordinateFrame_mdiffAt
      (I := I) (hamiltonPField (I := I) (S.base.metric s))
      x0 x hx slots
    convert h using 1
    funext y
    congr 1
    funext r
    fin_cases r <;> simp [slots, vec3]
  · intro t _ht x hx
    have h := tensor0SField_coordinateFrame_mdiffAt
      (I := I) (hamiltonPTimeDerivativeField (I := I) (S.base.metric t))
      x0 x hx slots
    convert h using 1
    funext y
    congr 1
    funext r
    fin_cases r <;> simp [slots, vec3]
  · intro t ht x _hx
    exact hamiltonPField_hasDerivWithinAt_of_solution
      (I := I) S hS ⟨t, ht⟩ x
        (vec3 (I := I)
          (coordinateFrameAt (I := I) x0 a x)
          (coordinateFrameAt (I := I) x0 b x)
          (coordinateFrameAt (I := I) x0 c x))

private theorem hamiltonNablaPField_hasDerivWithinAt_coordinateFrame
    [I.Boundaryless] [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x0 : M) (d a b c : CoordinateIdx (𝕜 := Real) E) :
    let frame := coordinateFrameAt (I := I) x0
    let gammaDt := christoffelEvolutionRHSInFrame
      (M := M) (coordInv (I := I) S x0)
      (nablaRicComp (I := I) S frame) (t : Real) x0
    HasDerivWithinAt
      (fun s : Real =>
        hamiltonNablaPField (I := I) (S.base.metric s) x0
          (vec4 (I := I)
            (frame d x0) (frame a x0) (frame b x0) (frame c x0)))
      (hamiltonNablaPTimeDerivativeField
            (I := I) (S.base.metric (t : Real)) x0
            (vec4 (I := I)
              (frame d x0) (frame a x0) (frame b x0) (frame c x0)) -
        ∑ p : CoordinateIdx (𝕜 := Real) E,
          gammaDt d a p *
            hamiltonPField (I := I) (S.base.metric (t : Real)) x0
              (vec3 (I := I) (frame p x0) (frame b x0) (frame c x0)) -
        ∑ p : CoordinateIdx (𝕜 := Real) E,
          gammaDt d b p *
            hamiltonPField (I := I) (S.base.metric (t : Real)) x0
              (vec3 (I := I) (frame a x0) (frame p x0) (frame c x0)) -
        ∑ p : CoordinateIdx (𝕜 := Real) E,
          gammaDt d c p *
            hamiltonPField (I := I) (S.base.metric (t : Real)) x0
              (vec3 (I := I) (frame a x0) (frame b x0) (frame p x0)))
      D.carrier (t : Real) := by
  classical
  dsimp only
  let frame := coordinateFrameAt (I := I) x0
  let hframe := coordinateFrameAt_isLocalFrame_one (I := I) x0
  let gammaDt := christoffelEvolutionRHSInFrame
    (M := M) (coordInv (I := I) S x0)
    (nablaRicComp (I := I) S frame) (t : Real) x0
  have hx0 : x0 ∈ coordinateFrameSet (I := I) x0 :=
    coordinateFrameAt_mem (I := I) x0
  have hpartial :
      HasDerivWithinAt
        (fun s : Real =>
          mvfderiv (I := I)
            (fun y : M => hamiltonPField (I := I) (S.base.metric s) y
              (vec3 (I := I) (frame a y) (frame b y) (frame c y)))
            x0 (frame d x0))
        (mvfderiv (I := I)
          (fun y : M =>
            hamiltonPTimeDerivativeField
              (I := I) (S.base.metric (t : Real)) y
              (vec3 (I := I) (frame a y) (frame b y) (frame c y)))
          x0 (frame d x0))
        D.carrier (t : Real) := by
    exact fixedBaseExtDerivTimeDerivativeOnRegular_apply
      (I := I) (h := hamiltonPTimeDerivativeField_fixedBase
        (I := I) S hS x0 a b c)
      (t := (t : Real)) t.2 (x := x0) hx0 (frame d x0)
  have hP (i j k : CoordinateIdx (𝕜 := Real) E) :
      HasDerivWithinAt
        (fun s : Real =>
          hamiltonPField (I := I) (S.base.metric s) x0
            (vec3 (I := I) (frame i x0) (frame j x0) (frame k x0)))
        (hamiltonPTimeDerivativeField
          (I := I) (S.base.metric (t : Real)) x0
          (vec3 (I := I) (frame i x0) (frame j x0) (frame k x0)))
        D.carrier (t : Real) := by
    exact hamiltonPField_hasDerivWithinAt_of_solution
      (I := I) S hS t x0
        (vec3 (I := I) (frame i x0) (frame j x0) (frame k x0))
  have hmetric := coordMetricMix (I := I) S hS x0
    (coordMetricDeriv (I := I) S hS x0)
  have hgamma (i j p : CoordinateIdx (𝕜 := Real) E) :
      HasDerivWithinAt
        (fun s : Real =>
          christoffelSymbolInFrame (S.family.connection s) frame hframe
            x0 i j p)
        (gammaDt i j p) D.carrier (t : Real) := by
    simpa [frame, hframe, gammaDt] using
      coordGammaEvolution (I := I) S hS x0 hmetric t x0 hx0 i j p
  have hfirst := HasDerivWithinAt.fun_sum
    (u := Finset.univ) (fun p _ => (hgamma d a p).mul (hP p b c))
  have hsecond := HasDerivWithinAt.fun_sum
    (u := Finset.univ) (fun p _ => (hgamma d b p).mul (hP a p c))
  have hthird := HasDerivWithinAt.fun_sum
    (u := Finset.univ) (fun p _ => (hgamma d c p).mul (hP a b p))
  have hraw := ((hpartial.sub hfirst).sub hsecond).sub hthird
  refine (hraw.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => ?_) ?_).congr_deriv ?_
  · simpa [frame, hframe, SolutionFamily.connection, SolutionOn.family, metricCov, hamiltonNablaPField] using
      metricNabla0S_three_apply_coordinateFrame
        (S.base.metric s) (hamiltonPField (S.base.metric s)) x0 d a b c
  · simpa [frame, hframe, SolutionFamily.connection, SolutionOn.family, metricCov, hamiltonNablaPField] using
      metricNabla0S_three_apply_coordinateFrame
        (S.base.metric (t : Real)) (hamiltonPField (S.base.metric (t : Real))) x0 d a b c
  · have htime := metricNabla0S_three_apply_coordinateFrame
        (S.base.metric (t : Real)) (hamiltonPTimeDerivativeField (S.base.metric (t : Real))) x0 d a b c
    dsimp only at htime
    simp only [SolutionFamily.connection, SolutionOn.family, metricCov] at htime ⊢
    rw [hamiltonNablaPTimeDerivativeField, htime]
    simp_rw [Finset.sum_add_distrib]
    ring

private def connectionVariationPFirstFieldPerm : Equiv.Perm (Fin 6) where
  toFun q :=
    if q = 0 then 2 else if q = 1 then 3 else if q = 2 then 0 else
      if q = 3 then 1 else if q = 4 then 4 else 5
  invFun q :=
    if q = 0 then 2 else if q = 1 then 3 else if q = 2 then 0 else
      if q = 3 then 1 else if q = 4 then 4 else 5
  left_inv q := by
    fin_cases q <;> simp
  right_inv q := by
    fin_cases q <;> simp

private def connectionVariationPSecondFieldPerm : Equiv.Perm (Fin 6) where
  toFun q :=
    if q = 0 then 2 else if q = 1 then 4 else if q = 2 then 0 else
      if q = 3 then 3 else if q = 4 then 1 else 5
  invFun q :=
    if q = 0 then 2 else if q = 1 then 4 else if q = 2 then 0 else
      if q = 3 then 3 else if q = 4 then 1 else 5
  left_inv q := by
    fin_cases q <;> simp
  right_inv q := by
    fin_cases q <;> simp

private def connectionVariationPThirdFieldPerm : Equiv.Perm (Fin 6) where
  toFun q :=
    if q = 0 then 2 else if q = 1 then 5 else if q = 2 then 0 else
      if q = 3 then 3 else if q = 4 then 4 else 1
  invFun q :=
    if q = 0 then 2 else if q = 1 then 5 else if q = 2 then 0 else
      if q = 3 then 3 else if q = 4 then 4 else 1
  left_inv q := by
    fin_cases q <;> simp
  right_inv q := by
    fin_cases q <;> simp

private noncomputable def connectionVariationPFirstField
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4 :=
  metricTraceFirstTwoField (I := I) (M := M) g
    (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
      connectionVariationPFirstFieldPerm
      (tensor0SFieldProduct (∞ : WithTop ℕ∞)
        (ricciFlowConnectionVariationField (I := I) g)
        (hamiltonPField (I := I) g)))

private noncomputable def connectionVariationPSecondField
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4 :=
  metricTraceFirstTwoField (I := I) (M := M) g
    (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
      connectionVariationPSecondFieldPerm
      (tensor0SFieldProduct (∞ : WithTop ℕ∞)
        (ricciFlowConnectionVariationField (I := I) g)
        (hamiltonPField (I := I) g)))

private noncomputable def connectionVariationPThirdField
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4 :=
  metricTraceFirstTwoField (I := I) (M := M) g
    (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
      connectionVariationPThirdFieldPerm
      (tensor0SFieldProduct (∞ : WithTop ℕ∞)
        (ricciFlowConnectionVariationField (I := I) g)
        (hamiltonPField (I := I) g)))

noncomputable def hamiltonNablaPTimeVariationField
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 4 :=
  hamiltonNablaPTimeDerivativeField (I := I) g -
    connectionVariationPFirstField (I := I) g -
    connectionVariationPSecondField (I := I) g -
    connectionVariationPThirdField (I := I) g

theorem HamiltonHarnack.connectionVariationPFirstField_apply_basis
    [T2Space M]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (M := M) g x basis gInv)
    (D A B C : TangentSpace I x) :
    connectionVariationPFirstField (I := I) g x
        (vec4 (I := I) D A B C) =
      ∑ p : Idx, ∑ q : Idx,
        gInv p q *
          (ricciFlowConnectionVariationField (I := I) g x
              (vec3 (I := I) D A (basis p)) *
            hamiltonPField (I := I) g x
              (vec3 (I := I) (basis q) B C)) := by
  rw [connectionVariationPFirstField, metricTraceFirstTwoField_apply,
    metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis gInv hinv]
  unfold metricTrace0S2InBasis
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  rw [Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply,
    tensor0SField_product_apply]
  congr 1
  · apply congrArg (fun slots =>
      ricciFlowConnectionVariationField (I := I) g x slots)
    funext r
    fin_cases r <;> rfl
  · apply congrArg (fun slots => hamiltonPField (I := I) g x slots)
    funext r
    fin_cases r <;> rfl

theorem HamiltonHarnack.connectionVariationPSecondField_apply_basis
    [T2Space M]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (M := M) g x basis gInv)
    (D A B C : TangentSpace I x) :
    connectionVariationPSecondField (I := I) g x
        (vec4 (I := I) D A B C) =
      ∑ p : Idx, ∑ q : Idx,
        gInv p q *
          (ricciFlowConnectionVariationField (I := I) g x
              (vec3 (I := I) D B (basis p)) *
            hamiltonPField (I := I) g x
              (vec3 (I := I) A (basis q) C)) := by
  rw [connectionVariationPSecondField, metricTraceFirstTwoField_apply,
    metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis gInv hinv]
  unfold metricTrace0S2InBasis
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  rw [Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply,
    tensor0SField_product_apply]
  congr 1
  · apply congrArg (fun slots =>
      ricciFlowConnectionVariationField (I := I) g x slots)
    funext r
    fin_cases r <;> rfl
  · apply congrArg (fun slots => hamiltonPField (I := I) g x slots)
    funext r
    fin_cases r <;> rfl

theorem HamiltonHarnack.connectionVariationPThirdField_apply_basis
    [T2Space M]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (M := M) g x basis gInv)
    (D A B C : TangentSpace I x) :
    connectionVariationPThirdField (I := I) g x
        (vec4 (I := I) D A B C) =
      ∑ p : Idx, ∑ q : Idx,
        gInv p q *
          (ricciFlowConnectionVariationField (I := I) g x
              (vec3 (I := I) D C (basis p)) *
            hamiltonPField (I := I) g x
              (vec3 (I := I) A B (basis q))) := by
  rw [connectionVariationPThirdField, metricTraceFirstTwoField_apply,
    metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis gInv hinv]
  unfold metricTrace0S2InBasis
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  rw [Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply,
    tensor0SField_product_apply]
  congr 1
  · apply congrArg (fun slots =>
      ricciFlowConnectionVariationField (I := I) g x slots)
    funext r
    fin_cases r <;> rfl
  · apply congrArg (fun slots => hamiltonPField (I := I) g x slots)
    funext r
    fin_cases r <;> rfl

private theorem christoffelEvolutionRHSInFrame_tensor_contraction
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (s : Real) (x0 : M)
    (i j : CoordinateIdx (𝕜 := Real) E)
    (A : CoordinateIdx (𝕜 := Real) E -> Real) :
    let frame := coordinateFrameAt (I := I) x0
    let gInv := fun p q => coordInv (I := I) S x0 s x0 p q
    (∑ p : CoordinateIdx (𝕜 := Real) E,
        christoffelEvolutionRHSInFrame
            (M := M) (coordInv (I := I) S x0)
            (nablaRicComp (I := I) S frame) s x0 i j p * A p) =
      ∑ p : CoordinateIdx (𝕜 := Real) E,
        ∑ q : CoordinateIdx (𝕜 := Real) E,
          gInv p q *
            (ricciFlowConnectionVariationField (I := I) (S.base.metric s) x0
              (vec3 (I := I) (frame i x0) (frame j x0) (frame p x0)) *
              A q) := by
  classical
  dsimp only
  let frame := coordinateFrameAt (I := I) x0
  let basis := coordinateFrameAtToBasis (I := I) x0
  let gInv := fun p q => coordInv (I := I) S x0 s x0 p q
  have hinv : MetricInverseInBasis
      (I := I) (M := M) (S.base.metric s) x0 basis gInv := by
    simpa [basis, gInv, SolutionOn.family] using
      coordInvReal (I := I) S x0 s
  have hInv (p q : CoordinateIdx (𝕜 := Real) E) :
      gInv p q = gInv q p :=
    MetricInverseInBasis.symmetric (I := I) (M := M) (S.base.metric s) x0
      basis gInv hinv p q
  simp_rw [christoffelEvolutionRHSInFrame_eq_connectionVariationField
    (I := I) S s x0]
  calc
    (∑ p : CoordinateIdx (𝕜 := Real) E,
        (∑ q : CoordinateIdx (𝕜 := Real) E,
          gInv p q *
            ricciFlowConnectionVariationField (I := I) (S.base.metric s) x0
              (vec3 (I := I) (frame i x0) (frame j x0) (frame q x0))) * A p) =
      ∑ p : CoordinateIdx (𝕜 := Real) E,
        ∑ q : CoordinateIdx (𝕜 := Real) E,
          gInv p q *
            (ricciFlowConnectionVariationField (I := I) (S.base.metric s) x0
              (vec3 (I := I) (frame i x0) (frame j x0) (frame q x0)) *
              A p) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        ring
    _ = ∑ q : CoordinateIdx (𝕜 := Real) E,
        ∑ p : CoordinateIdx (𝕜 := Real) E,
          gInv p q *
            (ricciFlowConnectionVariationField (I := I) (S.base.metric s) x0
              (vec3 (I := I) (frame i x0) (frame j x0) (frame q x0)) *
              A p) := by
        rw [Finset.sum_comm]
    _ = ∑ p : CoordinateIdx (𝕜 := Real) E,
        ∑ q : CoordinateIdx (𝕜 := Real) E,
          gInv p q *
            (ricciFlowConnectionVariationField (I := I) (S.base.metric s) x0
              (vec3 (I := I) (frame i x0) (frame j x0) (frame p x0)) *
              A q) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [hInv q p]

private theorem hamiltonNablaPTimeVariationField_apply_coordinateFrame
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (s : Real) (x0 : M)
    (d a b c : CoordinateIdx (𝕜 := Real) E) :
    let frame := coordinateFrameAt (I := I) x0
    let gammaDt := christoffelEvolutionRHSInFrame
      (M := M) (coordInv (I := I) S x0)
      (nablaRicComp (I := I) S frame) s x0
    hamiltonNablaPTimeVariationField
          (I := I) (S.base.metric s) x0
          (vec4 (I := I)
            (frame d x0) (frame a x0) (frame b x0) (frame c x0)) =
      hamiltonNablaPTimeDerivativeField
            (I := I) (S.base.metric s) x0
            (vec4 (I := I)
              (frame d x0) (frame a x0) (frame b x0) (frame c x0)) -
        ∑ p : CoordinateIdx (𝕜 := Real) E,
          gammaDt d a p *
            hamiltonPField (I := I) (S.base.metric s) x0
              (vec3 (I := I) (frame p x0) (frame b x0) (frame c x0)) -
        ∑ p : CoordinateIdx (𝕜 := Real) E,
          gammaDt d b p *
            hamiltonPField (I := I) (S.base.metric s) x0
              (vec3 (I := I) (frame a x0) (frame p x0) (frame c x0)) -
        ∑ p : CoordinateIdx (𝕜 := Real) E,
          gammaDt d c p *
            hamiltonPField (I := I) (S.base.metric s) x0
              (vec3 (I := I) (frame a x0) (frame b x0) (frame p x0)) := by
  classical
  dsimp only
  let frame := coordinateFrameAt (I := I) x0
  let basis := coordinateFrameAtToBasis (I := I) x0
  let gInv := fun p q => coordInv (I := I) S x0 s x0 p q
  have hinv : MetricInverseInBasis
      (I := I) (M := M) (S.base.metric s) x0 basis gInv := by
    simpa [basis, gInv, SolutionOn.family] using
      coordInvReal (I := I) S x0 s
  rw [hamiltonNablaPTimeVariationField]
  simp only [ContMDiffSection.coe_sub, Pi.sub_apply,
    Tensor0SSpace.sub_apply]
  rw [connectionVariationPFirstField_apply_basis
      (I := I) (S.base.metric s) basis gInv hinv,
    connectionVariationPSecondField_apply_basis
      (I := I) (S.base.metric s) basis gInv hinv,
    connectionVariationPThirdField_apply_basis
      (I := I) (S.base.metric s) basis gInv hinv]
  simp only [basis, gInv, coordinateFrameAt_toBasis_apply]
  rw [← christoffelEvolutionRHSInFrame_tensor_contraction
      (I := I) S s x0 d a
        (fun p => hamiltonPField (I := I) (S.base.metric s) x0
          (vec3 (I := I) (frame p x0) (frame b x0) (frame c x0))),
    ← christoffelEvolutionRHSInFrame_tensor_contraction
      (I := I) S s x0 d b
        (fun p => hamiltonPField (I := I) (S.base.metric s) x0
          (vec3 (I := I) (frame a x0) (frame p x0) (frame c x0))),
    ← christoffelEvolutionRHSInFrame_tensor_contraction
      (I := I) S s x0 d c
        (fun p => hamiltonPField (I := I) (S.base.metric s) x0
          (vec3 (I := I) (frame a x0) (frame b x0) (frame p x0)))]

private theorem hamiltonNablaPField_hasDerivWithinAt_coordinateFrame_actual
    [I.Boundaryless] [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x0 : M) (d a b c : CoordinateIdx (𝕜 := Real) E) :
    HasDerivWithinAt
      (fun s : Real =>
        hamiltonNablaPField (I := I) (S.base.metric s) x0
          (vec4 (I := I)
            (coordinateFrameAt (I := I) x0 d x0)
            (coordinateFrameAt (I := I) x0 a x0)
            (coordinateFrameAt (I := I) x0 b x0)
            (coordinateFrameAt (I := I) x0 c x0)))
      (hamiltonNablaPTimeVariationField
        (I := I) (S.base.metric (t : Real)) x0
          (vec4 (I := I)
            (coordinateFrameAt (I := I) x0 d x0)
            (coordinateFrameAt (I := I) x0 a x0)
            (coordinateFrameAt (I := I) x0 b x0)
            (coordinateFrameAt (I := I) x0 c x0)))
      D.carrier (t : Real) := by
  have hraw := hamiltonNablaPField_hasDerivWithinAt_coordinateFrame
    (I := I) S hS t x0 d a b c
  exact hraw.congr_deriv
    (hamiltonNablaPTimeVariationField_apply_coordinateFrame
      (I := I) S (t : Real) x0 d a b c).symm

theorem hamiltonNablaPField_hasDerivWithinAt_of_ricci_flow
    [I.Boundaryless] [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x0 : M) (v : Fin 4 → TangentSpace I x0) :
    HasDerivWithinAt
      (fun s : Real => hamiltonNablaPField (I := I) (S.base.metric s) x0 v)
      (hamiltonNablaPTimeVariationField
        (I := I) (S.base.metric (t : Real)) x0 v)
      D.carrier (t : Real) := by
  refine tensor0S_eval_hasDerivWithinAt_of_components (coordinateFrameAtToBasis (I := I) x0)
    (fun s => hamiltonNablaPField (S.base.metric s) x0)
    (hamiltonNablaPTimeVariationField (S.base.metric (t : Real)) x0) ?_ v
  intro m
  let frame := coordinateFrameAt (I := I) x0
  have hvec : (fun q => (coordinateFrameAtToBasis (I := I) x0) (m q)) =
      vec4 (frame (m 0) x0) (frame (m 1) x0) (frame (m 2) x0) (frame (m 3) x0) := by
    funext q
    rw [coordinateFrameAt_toBasis_apply]
    fin_cases q <;> rfl
  rw [hvec]
  exact hamiltonNablaPField_hasDerivWithinAt_coordinateFrame_actual S hS t x0 (m 0) (m 1) (m 2) (m 3)

private noncomputable def ricciNablaPTraceField
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2 :=
  metricTraceFirstTwoField (I := I) (M := M) g
    (metricTraceFirstTwoField (I := I) (M := M) g
      (Tensor0SField.domDomCongr (∞ : WithTop ℕ∞)
        (Equiv.swap (1 : Fin 6) 2)
        (tensor0SFieldProduct (s := 2) (q := 4) (∞ : WithTop ℕ∞)
          (metricRicci (I := I) (M := M) g :
            Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
              (n := (∞ : WithTop ℕ∞)) 2)
          (hamiltonNablaPField (I := I) g))))

noncomputable def HamiltonHarnack.hamiltonDivPTimeDerivativeField
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2 :=
  metricTraceFirstTwoField (I := I) (M := M) g
      (hamiltonNablaPTimeVariationField (I := I) g) +
    (2 : Real) • ricciNablaPTraceField (I := I) g

theorem HamiltonHarnack.ricciNablaPTraceField_apply_basis
    [T2Space M]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (M := M) g x basis gInv)
    (A B : TangentSpace I x) :
    ricciNablaPTraceField (I := I) g x (vec2 (I := I) A B) =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j *
          (∑ k : Idx, ∑ l : Idx,
            gInv k l *
              (metricRicci (I := I) (M := M) g x
                  (vec2 (I := I) (basis k) (basis i)) *
                hamiltonNablaPField (I := I) g x
                  (vec4 (I := I) (basis l) (basis j) A B))) := by
  rw [ricciNablaPTraceField, metricTraceFirstTwoField_apply,
    metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis gInv hinv]
  unfold metricTrace0S2InBasis
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis gInv hinv]
  unfold metricTrace0S2InBasis
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  rw [Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply,
    tensor0SField_product_apply]
  have hleft :
      ((fun q => metricTraceInput (I := I) (basis k) (basis l)
        (metricTraceInput (I := I) (basis i) (basis j)
          (vec2 (I := I) A B)) ((Equiv.swap (1 : Fin 6) 2) q)) ∘
          Fin.castAdd 4) =
        vec2 (I := I) (basis k) (basis i) := by
    funext q
    fin_cases q <;> rfl
  have hright :
      ((fun q => metricTraceInput (I := I) (basis k) (basis l)
        (metricTraceInput (I := I) (basis i) (basis j)
          (vec2 (I := I) A B)) ((Equiv.swap (1 : Fin 6) 2) q)) ∘
          Fin.natAdd 2) =
        vec4 (I := I) (basis l) (basis j) A B := by
    funext q
    fin_cases q <;> rfl
  rw [hleft, hright]

theorem HamiltonHarnack.hamiltonDivPTimeDerivativeField_apply_basis
    [T2Space M]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (M := M) g x basis gInv)
    (A B : TangentSpace I x) :
    hamiltonDivPTimeDerivativeField (I := I) g x (vec2 (I := I) A B) =
      (∑ i : Idx, ∑ j : Idx,
        gInv i j *
          hamiltonNablaPTimeVariationField (I := I) g x
            (vec4 (I := I) (basis i) (basis j) A B)) +
        2 * ricciNablaPTraceField (I := I) g x
          (vec2 (I := I) A B) := by
  rw [hamiltonDivPTimeDerivativeField]
  simp only [ContMDiffSection.coe_add, Pi.add_apply,
    ContMDiffSection.coe_smul, Pi.smul_apply, Tensor0SSpace.add_apply,
    Tensor0SSpace.smul_apply, smul_eq_mul]
  rw [metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis gInv hinv]
  unfold metricTrace0S2InBasis
  have htrace (i j : Idx) :
      metricTraceInput (I := I) (basis i) (basis j) (vec2 (I := I) A B) =
        vec4 (I := I) (basis i) (basis j) A B := by
    funext q
    fin_cases q <;> rfl
  simp_rw [htrace]

private theorem inverse_metric_derivative_trace_contraction
    {Idx : Type*} [Fintype Idx]
    (gInv Ric NP : Idx -> Idx -> Real)
    (hInv : forall i j, gInv i j = gInv j i) :
    (∑ i, ∑ j,
        (2 * ∑ k, ∑ l, gInv i k * gInv j l * Ric k l) * NP i j) =
      2 * ∑ i, ∑ j, gInv i j *
        (∑ k, ∑ l, gInv k l * (Ric k i * NP l j)) := by
  classical
  have hreorder :
      (∑ i, ∑ j, ∑ k, ∑ l,
        gInv i j * gInv k l * Ric k i * NP l j) =
      ∑ l, ∑ j, ∑ k, ∑ i,
        gInv i j * gInv k l * Ric k i * NP l j := by
    calc
      (∑ i, ∑ j, ∑ k, ∑ l,
          gInv i j * gInv k l * Ric k i * NP l j) =
        ∑ i, ∑ j, ∑ l, ∑ k,
          gInv i j * gInv k l * Ric k i * NP l j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
      _ = ∑ i, ∑ l, ∑ j, ∑ k,
          gInv i j * gInv k l * Ric k i * NP l j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
      _ = ∑ l, ∑ i, ∑ j, ∑ k,
          gInv i j * gInv k l * Ric k i * NP l j := by
            rw [Finset.sum_comm]
      _ = ∑ l, ∑ j, ∑ i, ∑ k,
          gInv i j * gInv k l * Ric k i * NP l j := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_comm]
      _ = ∑ l, ∑ j, ∑ k, ∑ i,
          gInv i j * gInv k l * Ric k i * NP l j := by
            refine Finset.sum_congr rfl fun l _ => ?_
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
  have hterm :
      (∑ l, ∑ j, ∑ k, ∑ i,
        gInv i j * gInv k l * Ric k i * NP l j) =
      ∑ i, ∑ j, ∑ k, ∑ l,
        gInv i k * gInv j l * Ric k l * NP i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hInv l j, hInv k i]
    ring_nf
  calc
    (∑ i, ∑ j,
        (2 * ∑ k, ∑ l, gInv i k * gInv j l * Ric k l) * NP i j) =
      2 * ∑ i, ∑ j, ∑ k, ∑ l,
        gInv i k * gInv j l * Ric k l * NP i j := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          ring_nf
    _ = 2 * ∑ l, ∑ j, ∑ k, ∑ i,
        gInv i j * gInv k l * Ric k i * NP l j := by rw [hterm]
    _ = 2 * ∑ i, ∑ j, ∑ k, ∑ l,
        gInv i j * gInv k l * Ric k i * NP l j := by rw [hreorder]
    _ = 2 * ∑ i, ∑ j, gInv i j *
        (∑ k, ∑ l, gInv k l * (Ric k i * NP l j)) := by
          simp only [Finset.mul_sum]
          ring_nf

private theorem inverseMetricEvolution_hamiltonNablaP_contraction
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : Real) (x0 : M) (A B : TangentSpace I x0) :
    let frame := coordinateFrameAt (I := I) x0
    (∑ i : CoordinateIdx (𝕜 := Real) E,
      ∑ j : CoordinateIdx (𝕜 := Real) E,
        inverseMetricEvolutionRHSInFrame
            (I := I) S (coordInv (I := I) S x0) frame t x0 i j *
          hamiltonNablaPField (I := I) (S.base.metric t) x0
            (vec4 (I := I) (frame i x0) (frame j x0) A B)) =
      2 * ricciNablaPTraceField (I := I) (S.base.metric t) x0
        (vec2 (I := I) A B) := by
  classical
  dsimp only
  let frame := coordinateFrameAt (I := I) x0
  let basis := coordinateFrameAtToBasis (I := I) x0
  let g := S.base.metric t
  let gInv := fun i j => coordInv (I := I) S x0 t x0 i j
  let Ric := fun i j => metricRicci (I := I) (M := M) g x0
    (vec2 (I := I) (basis i) (basis j))
  let NP := fun i j => hamiltonNablaPField (I := I) g x0
    (vec4 (I := I) (basis i) (basis j) A B)
  have hinv : MetricInverseInBasis
      (I := I) (M := M) g x0 basis gInv := by
    simpa [g, basis, gInv, SolutionOn.family] using
      coordInvReal (I := I) S x0 t
  have hInv (i j : CoordinateIdx (𝕜 := Real) E) :
      gInv i j = gInv j i :=
    MetricInverseInBasis.symmetric (I := I) (M := M) g x0 basis gInv hinv i j
  have hRicComp (i j : CoordinateIdx (𝕜 := Real) E) :
      ricciCompInFrame (I := I) S frame t x0 i j = Ric i j := by
    change S.ricciAt t x0
        (vec2 (I := I) (frame i x0) (frame j x0)) =
      metricRicci (I := I) (M := M) g x0
        (vec2 (I := I) (basis i) (basis j))
    rw [show basis i = frame i x0 from
        coordinateFrameAt_toBasis_apply (I := I) x0 i,
      show basis j = frame j x0 from
        coordinateFrameAt_toBasis_apply (I := I) x0 j,
      SolutionOn.ricciAt_eq]
    rfl
  have hRaised (i j : CoordinateIdx (𝕜 := Real) E) :
      raisedRicciCompInFrame
          (I := I) S (coordInv (I := I) S x0) frame t x0 i j =
        ∑ k, ∑ l, gInv i k * gInv j l * Ric k l := by
    rw [raisedRicciCompInFrame_apply]
    simp_rw [hRicComp]
    rfl
  have hInvDt (i j : CoordinateIdx (𝕜 := Real) E) :
      inverseMetricEvolutionRHSInFrame
          (I := I) S (coordInv (I := I) S x0) frame t x0 i j =
        2 * (∑ k, ∑ l, gInv i k * gInv j l * Ric k l) := by
    rw [inverseMetricEvolutionRHSInFrame, hRaised]
  have hNPComp (i j : CoordinateIdx (𝕜 := Real) E) :
      hamiltonNablaPField (I := I) g x0
          (vec4 (I := I) (frame i x0) (frame j x0) A B) = NP i j := by
    simp only [NP, basis, frame, coordinateFrameAt_toBasis_apply]
  have hTrace := ricciNablaPTraceField_apply_basis
    (I := I) g basis gInv hinv A B
  calc
    (∑ i, ∑ j,
        inverseMetricEvolutionRHSInFrame
            (I := I) S (coordInv (I := I) S x0) frame t x0 i j *
          hamiltonNablaPField (I := I) g x0
            (vec4 (I := I) (frame i x0) (frame j x0) A B)) =
      ∑ i, ∑ j,
        (2 * ∑ k, ∑ l, gInv i k * gInv j l * Ric k l) * NP i j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hInvDt, hNPComp]
    _ = 2 * ∑ i, ∑ j, gInv i j *
        (∑ k, ∑ l, gInv k l * (Ric k i * NP l j)) :=
      inverse_metric_derivative_trace_contraction gInv Ric NP hInv
    _ = 2 * ricciNablaPTraceField (I := I) g x0
        (vec2 (I := I) A B) := by rw [hTrace]

theorem hamiltonDivPAt_apply_eq_trace_hamiltonNablaP
    [T2Space M]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (M := M) g x basis gInv)
    (A B : TangentSpace I x) :
    hamiltonDivPAt (I := I) g x (vec2 (I := I) A B) =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j * hamiltonNablaPField (I := I) g x
          (vec4 (I := I) (basis i) (basis j) A B) := by
  rw [hamiltonDivPAt_apply (I := I) g basis gInv hinv A B]
  simp only [hamiltonNablaPField_apply, mul_sub,
    Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [metricNabla2Ric_last_two_symm (I := I) (M := M)]

theorem hamiltonMOriginField_apply
    [T2Space M]
    (origin time : Real) (g : SmoothRiemannianMetric I M) (x : M) :
    hamiltonMOriginField (I := I) origin time g x =
      hamiltonDivPAt (I := I) g x +
        hamiltonCurvatureRicciAt (I := I) g x +
        (1 / (2 * (time - origin)) : Real) •
          metricRicci (I := I) (M := M) g x := by
  classical
  let basis := DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtToBasis
    (I := I) x
  let gInv : DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E ->
      DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E -> Real :=
    fun i j =>
      DifferentialGeometry.Tensor.Coordinates.inverseMetricFlatModelInChartComponent
        (I := I) g x i j (extChartAt I x x)
  have hinv : MetricInverseInBasis (I := I) (M := M) g x basis gInv := by
    simpa [basis, gInv] using
      (DifferentialGeometry.Tensor.Coordinates.inverseMetricFlatModelInChart_metricInverseInBasis_center
        (I := I) g x)
  apply tensor0SSpace_ext (I := I) 2 x
  intro v
  let A := v 0
  let B := v 1
  have hv : v = vec2 (I := I) A B := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  have hdiv :
      hamiltonDivPField (I := I) g x (vec2 (I := I) A B) =
        hamiltonDivPAt (I := I) g x (vec2 (I := I) A B) := by
    rw [hamiltonDivPField, metricTraceFirstTwoField_apply,
      metricTraceFirstTwo0STensor_apply,
      metricTraceFirstTwo0SAt_eq_sum_basis (I := I) g basis gInv hinv]
    rw [metricTrace0S2InBasis]
    trans ∑ i, ∑ j, gInv i j * hamiltonNablaPField (I := I) g x
      (vec4 (I := I) (basis i) (basis j) A B)
    · refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      apply congrArg (hamiltonNablaPField (I := I) g x)
      funext k
      fin_cases k <;> rfl
    · exact (hamiltonDivPAt_apply_eq_trace_hamiltonNablaP
        (I := I) g basis gInv hinv A B).symm
  rw [hamiltonMOriginField]
  simp only [ContMDiffSection.coe_add, Pi.add_apply,
    ContMDiffSection.coe_smul, Pi.smul_apply, Tensor0SSpace.add_apply,
    Tensor0SSpace.smul_apply]
  rw [hdiv, hamiltonCurvatureRicciField_eq_at_basis
    (I := I) g basis gInv hinv A B]

private theorem hamiltonDivPAt_hasDerivWithinAt_coordinateFrame
    [I.Boundaryless] [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x0 : M) (a b : CoordinateIdx (𝕜 := Real) E) :
    let frame := coordinateFrameAt (I := I) x0
    let gInv := fun s i j => coordInv (I := I) S x0 s x0 i j
    let gInvDt := fun i j =>
      inverseMetricEvolutionRHSInFrame
        (I := I) S (coordInv (I := I) S x0) frame (t : Real) x0 i j
    let gammaDt := christoffelEvolutionRHSInFrame
      (M := M) (coordInv (I := I) S x0)
      (nablaRicComp (I := I) S frame) (t : Real) x0
    HasDerivWithinAt
      (fun s : Real =>
        hamiltonDivPAt (I := I) (S.base.metric s) x0
          (vec2 (I := I) (frame a x0) (frame b x0)))
      (∑ i : CoordinateIdx (𝕜 := Real) E,
        ∑ j : CoordinateIdx (𝕜 := Real) E,
          (gInvDt i j *
              hamiltonNablaPField (I := I) (S.base.metric (t : Real)) x0
                (vec4 (I := I)
                  (frame i x0) (frame j x0) (frame a x0) (frame b x0)) +
            gInv (t : Real) i j *
              (hamiltonNablaPTimeDerivativeField
                    (I := I) (S.base.metric (t : Real)) x0
                    (vec4 (I := I)
                      (frame i x0) (frame j x0) (frame a x0) (frame b x0)) -
                ∑ p : CoordinateIdx (𝕜 := Real) E,
                  gammaDt i j p *
                    hamiltonPField (I := I) (S.base.metric (t : Real)) x0
                      (vec3 (I := I) (frame p x0) (frame a x0) (frame b x0)) -
                ∑ p : CoordinateIdx (𝕜 := Real) E,
                  gammaDt i a p *
                    hamiltonPField (I := I) (S.base.metric (t : Real)) x0
                      (vec3 (I := I) (frame j x0) (frame p x0) (frame b x0)) -
                ∑ p : CoordinateIdx (𝕜 := Real) E,
                  gammaDt i b p *
                    hamiltonPField (I := I) (S.base.metric (t : Real)) x0
                      (vec3 (I := I) (frame j x0) (frame a x0) (frame p x0)))))
      D.carrier (t : Real) := by
  classical
  dsimp only
  let frame := coordinateFrameAt (I := I) x0
  let basis := coordinateFrameAtToBasis (I := I) x0
  let gInv := fun s i j => coordInv (I := I) S x0 s x0 i j
  let gInvDt := fun i j =>
    inverseMetricEvolutionRHSInFrame
      (I := I) S (coordInv (I := I) S x0) frame (t : Real) x0 i j
  let gammaDt := christoffelEvolutionRHSInFrame
    (M := M) (coordInv (I := I) S x0)
    (nablaRicComp (I := I) S frame) (t : Real) x0
  have hx0 : x0 ∈ coordinateFrameSet (I := I) x0 :=
    coordinateFrameAt_mem (I := I) x0
  have hinv (s : Real) : MetricInverseInBasis
      (I := I) (M := M) (S.base.metric s) x0 basis (gInv s) := by
    simpa [basis, gInv, SolutionOn.family] using
      coordInvReal (I := I) S x0 s
  have happ (s : Real) :
      hamiltonDivPAt (I := I) (S.base.metric s) x0
          (vec2 (I := I) (frame a x0) (frame b x0)) =
        ∑ i : CoordinateIdx (𝕜 := Real) E,
          ∑ j : CoordinateIdx (𝕜 := Real) E,
            gInv s i j *
              hamiltonNablaPField (I := I) (S.base.metric s) x0
                (vec4 (I := I)
                  (frame i x0) (frame j x0) (frame a x0) (frame b x0)) := by
    simpa only [basis, gInv, coordinateFrameAt_toBasis_apply] using
      hamiltonDivPAt_apply_eq_trace_hamiltonNablaP
        (I := I) (S.base.metric s) basis (gInv s) (hinv s)
          (frame a x0) (frame b x0)
  have hInv (i j : CoordinateIdx (𝕜 := Real) E) :
      HasDerivWithinAt (fun s : Real => gInv s i j) (gInvDt i j)
        D.carrier (t : Real) := by
    simpa only [gInv, gInvDt, frame] using
      coordInvEvolution (I := I) S hS x0 t x0 hx0 i j
  have hNabla (i j : CoordinateIdx (𝕜 := Real) E) :=
    hamiltonNablaPField_hasDerivWithinAt_coordinateFrame
      (I := I) S hS t x0 i j a b
  have hraw := HasDerivWithinAt.fun_sum
    (u := (Finset.univ : Finset (CoordinateIdx (𝕜 := Real) E)))
    (fun i _ => HasDerivWithinAt.fun_sum
      (u := (Finset.univ : Finset (CoordinateIdx (𝕜 := Real) E)))
      (fun j _ => (hInv i j).mul (hNabla i j)))
  refine hraw.congr ?_ ?_
  · intro s _hs
    exact happ s
  · exact happ (t : Real)

private theorem hamiltonDivPAt_hasDerivWithinAt_coordinateFrame_actual
    [I.Boundaryless] [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x0 : M) (a b : CoordinateIdx (𝕜 := Real) E) :
    HasDerivWithinAt
      (fun s : Real =>
        hamiltonDivPAt (I := I) (S.base.metric s) x0
          (vec2 (I := I)
            (coordinateFrameAt (I := I) x0 a x0)
            (coordinateFrameAt (I := I) x0 b x0)))
      (hamiltonDivPTimeDerivativeField
        (I := I) (S.base.metric (t : Real)) x0
          (vec2 (I := I)
            (coordinateFrameAt (I := I) x0 a x0)
            (coordinateFrameAt (I := I) x0 b x0)))
      D.carrier (t : Real) := by
  classical
  let frame := coordinateFrameAt (I := I) x0
  let basis := coordinateFrameAtToBasis (I := I) x0
  let g := S.base.metric (t : Real)
  let gInv := fun i j => coordInv (I := I) S x0 (t : Real) x0 i j
  let gInvDt := fun i j =>
    inverseMetricEvolutionRHSInFrame
      (I := I) S (coordInv (I := I) S x0) frame (t : Real) x0 i j
  have hinv : MetricInverseInBasis
      (I := I) (M := M) g x0 basis gInv := by
    simpa [g, basis, gInv, SolutionOn.family] using
      coordInvReal (I := I) S x0 (t : Real)
  have hraw := hamiltonDivPAt_hasDerivWithinAt_coordinateFrame
    (I := I) S hS t x0 a b
  have hactual (i j : CoordinateIdx (𝕜 := Real) E) :=
    hamiltonNablaPTimeVariationField_apply_coordinateFrame
      (I := I) S (t : Real) x0 i j a b
  have hmetric := inverseMetricEvolution_hamiltonNablaP_contraction
    (I := I) S (t : Real) x0 (frame a x0) (frame b x0)
  have hfield := hamiltonDivPTimeDerivativeField_apply_basis
    (I := I) g basis gInv hinv (frame a x0) (frame b x0)
  refine hraw.congr_deriv ?_
  calc
    (∑ i, ∑ j,
        (gInvDt i j *
              hamiltonNablaPField (I := I) g x0
                (vec4 (I := I)
                  (frame i x0) (frame j x0) (frame a x0) (frame b x0)) +
          gInv i j *
            (hamiltonNablaPTimeDerivativeField (I := I) g x0
                (vec4 (I := I)
                  (frame i x0) (frame j x0) (frame a x0) (frame b x0)) -
              ∑ p, christoffelEvolutionRHSInFrame
                    (M := M) (coordInv (I := I) S x0)
                    (nablaRicComp (I := I) S frame) (t : Real) x0 i j p *
                  hamiltonPField (I := I) g x0
                    (vec3 (I := I)
                      (frame p x0) (frame a x0) (frame b x0)) -
              ∑ p, christoffelEvolutionRHSInFrame
                    (M := M) (coordInv (I := I) S x0)
                    (nablaRicComp (I := I) S frame) (t : Real) x0 i a p *
                  hamiltonPField (I := I) g x0
                    (vec3 (I := I)
                      (frame j x0) (frame p x0) (frame b x0)) -
              ∑ p, christoffelEvolutionRHSInFrame
                    (M := M) (coordInv (I := I) S x0)
                    (nablaRicComp (I := I) S frame) (t : Real) x0 i b p *
                  hamiltonPField (I := I) g x0
                    (vec3 (I := I)
                      (frame j x0) (frame a x0) (frame p x0))))) =
      ∑ i, ∑ j,
        (gInvDt i j *
              hamiltonNablaPField (I := I) g x0
                (vec4 (I := I)
                  (frame i x0) (frame j x0) (frame a x0) (frame b x0)) +
          gInv i j *
            hamiltonNablaPTimeVariationField (I := I) g x0
              (vec4 (I := I)
                (frame i x0) (frame j x0) (frame a x0) (frame b x0))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hactual i j]
    _ =
      (∑ i, ∑ j,
        gInvDt i j *
          hamiltonNablaPField (I := I) g x0
            (vec4 (I := I)
              (frame i x0) (frame j x0) (frame a x0) (frame b x0))) +
      ∑ i, ∑ j,
        gInv i j *
          hamiltonNablaPTimeVariationField (I := I) g x0
            (vec4 (I := I)
              (frame i x0) (frame j x0) (frame a x0) (frame b x0)) := by
        simp only [Finset.sum_add_distrib]
    _ = 2 * ricciNablaPTraceField (I := I) g x0
          (vec2 (I := I) (frame a x0) (frame b x0)) +
        ∑ i, ∑ j,
          gInv i j *
            hamiltonNablaPTimeVariationField (I := I) g x0
              (vec4 (I := I)
                (frame i x0) (frame j x0) (frame a x0) (frame b x0)) := by
        rw [show
          (∑ i, ∑ j,
            gInvDt i j *
              hamiltonNablaPField (I := I) g x0
                (vec4 (I := I)
                  (frame i x0) (frame j x0) (frame a x0) (frame b x0))) =
            2 * ricciNablaPTraceField (I := I) g x0
              (vec2 (I := I) (frame a x0) (frame b x0)) by
                simpa only [g, gInvDt, frame] using hmetric]
    _ = hamiltonDivPTimeDerivativeField (I := I) g x0
          (vec2 (I := I) (frame a x0) (frame b x0)) := by
        rw [hfield]
        simp only [basis, frame, coordinateFrameAt_toBasis_apply]
        ring_nf

theorem HamiltonHarnack.hamiltonDivPAt_hasDerivWithinAt_of_solution
    [I.Boundaryless] [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x0 : M) (v : Fin 2 → TangentSpace I x0) :
    HasDerivWithinAt
      (fun s : Real => hamiltonDivPAt (I := I) (S.base.metric s) x0 v)
      (hamiltonDivPTimeDerivativeField
        (I := I) (S.base.metric (t : Real)) x0 v)
      D.carrier (t : Real) := by
  refine tensor0S_eval_hasDerivWithinAt_of_components (coordinateFrameAtToBasis (I := I) x0)
    (fun s => hamiltonDivPAt (S.base.metric s) x0)
    (hamiltonDivPTimeDerivativeField (S.base.metric (t : Real)) x0) ?_ v
  intro m
  let frame := coordinateFrameAt (I := I) x0
  have hvec : (fun q => (coordinateFrameAtToBasis (I := I) x0) (m q)) =
      vec2 (frame (m 0) x0) (frame (m 1) x0) := by
    funext q
    rw [coordinateFrameAt_toBasis_apply]
    fin_cases q <;> rfl
  rw [hvec]
  exact hamiltonDivPAt_hasDerivWithinAt_coordinateFrame_actual S hS t x0 (m 0) (m 1)

theorem HamiltonHarnack.basisInvMetric_hasDerivWithinAt_of_solution
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {Idx : Type*} [Fintype Idx]
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) (basis : Module.Basis Idx Real (TangentSpace I x))
    (i j : Idx) :
    HasDerivWithinAt
      (fun s : Real => basisInvMetric (I := I) (S.base.metric s) x basis i j)
      (2 *
        (∑ a : Idx, ∑ b : Idx,
          basisInvMetric (I := I) (S.base.metric (t : Real)) x basis i a *
            basisInvMetric (I := I) (S.base.metric (t : Real)) x basis j b *
              metricRicci (I := I) (M := M) (S.base.metric (t : Real)) x
                (vec2 (I := I) (basis a) (basis b))))
      D.carrier (t : Real) := by
  classical
  let metric : Real -> Idx -> Idx -> Real := fun s a b =>
    (S.base.metric s).inner x (basis a) (basis b)
  let ric : Idx -> Idx -> Real := fun a b =>
    metricRicci (I := I) (M := M) (S.base.metric (t : Real)) x
      (vec2 (I := I) (basis a) (basis b))
  let gInv : Real -> Idx -> Idx -> Real := fun s =>
    basisInvMetric (I := I) (S.base.metric s) x basis
  let G : Real -> (Idx -> Real) →L[Real] (Idx -> Real) := fun s =>
    matrixCLM (Idx := Idx) (metric s)
  let Gdot : (Idx -> Real) →L[Real] (Idx -> Real) :=
    matrixCLM (Idx := Idx) (fun a b => (-2 : Real) * ric a b)
  let InvG : (Idx -> Real) →L[Real] (Idx -> Real) :=
    ContinuousLinearMap.inverse (G (t : Real))
  let dInv : (Idx -> Real) →L[Real] (Idx -> Real) :=
    -(InvG * Gdot * InvG)
  have hinv (s : Real) :
      MetricInverseInBasis (I := I) (M := M) (S.base.metric s) x basis (gInv s) := by
    simpa only [gInv] using
      basisInvMetric_isInverse (I := I) (S.base.metric s) x basis
  have hGInv (s : Real) :
      G s * matrixCLM (Idx := Idx) (gInv s) =
        ContinuousLinearMap.id Real (Idx -> Real) := by
    ext v a
    simpa [G, metric, mul_apply_eq_comp] using
      metric_mul_inverse_apply (metric s) (gInv s) (fun p q => (hinv s p q).2) v a
  have hInvG (s : Real) :
      matrixCLM (Idx := Idx) (gInv s) * G s =
        ContinuousLinearMap.id Real (Idx -> Real) := by
    ext v a
    simpa [G, metric, mul_apply_eq_comp] using
      inverse_mul_metric_apply (metric s) (gInv s) (fun p q => (hinv s p q).1) v a
  have hGinvertible (s : Real) : (G s).IsInvertible :=
    ContinuousLinearMap.IsInvertible.of_inverse (hGInv s) (hInvG s)
  have hInverse (s : Real) :
      ContinuousLinearMap.inverse (G s) = matrixCLM (Idx := Idx) (gInv s) :=
    ContinuousLinearMap.inverse_eq (hGInv s) (hInvG s)
  have hG : HasDerivWithinAt G Gdot D.carrier (t : Real) := by
    dsimp only [G, Gdot]
    unfold matrixCLM
    simpa [metric, ric] using
      (HasDerivWithinAt.fun_sum
        (u := (Finset.univ : Finset Idx))
        (A := fun a s =>
          ∑ b : Idx, metric s a b • frameEntryCLM (Idx := Idx) a b)
        (A' := fun a =>
          ∑ b : Idx, ((-2 : Real) * ric a b) • frameEntryCLM (Idx := Idx) a b)
        (s := D.carrier) (x := (t : Real))
        (fun a _ha => by
          simpa using
            (HasDerivWithinAt.fun_sum
              (u := (Finset.univ : Finset Idx))
              (A := fun b s => metric s a b • frameEntryCLM (Idx := Idx) a b)
              (A' := fun b =>
                ((-2 : Real) * ric a b) • frameEntryCLM (Idx := Idx) a b)
              (s := D.carrier) (x := (t : Real))
              (fun b _hb =>
                (metric_derivWithin_eq_neg_two_ricci
                  (I := I) S hS t x (basis a) (basis b)).smul_const
                    (frameEntryCLM (Idx := Idx) a b)))))
  have hInv :
      HasDerivWithinAt
        (fun s : Real => ContinuousLinearMap.inverse (G s))
        dInv D.carrier (t : Real) := by
    have hF :=
      (hasFDerivAt_clmInv (G (t : Real)) (hGinvertible (t : Real))).comp_hasFDerivWithinAt
        (t : Real) hG.hasFDerivWithinAt
    have hderiv := hF.hasDerivWithinAt
    rw [show (ContinuousLinearMap.inverse ∘ G) =
      (fun s : Real => ContinuousLinearMap.inverse (G s)) by rfl] at hderiv
    simpa [dInv, InvG, ContinuousLinearMap.mulLeftRight_apply] using hderiv
  have hApp := hInv.clm_apply
    (hasDerivWithinAt_const
      (x := (t : Real)) (s := D.carrier)
      (c := Pi.single (M := fun _ : Idx => Real) j (1 : Real)))
  have hProj :=
    (hasDerivWithinAt_const
      (x := (t : Real)) (s := D.carrier)
      (c := (ContinuousLinearMap.proj i : (Idx -> Real) →L[Real] Real))).clm_apply hApp
  have hsymm : forall a b : Idx, gInv (t : Real) a b = gInv (t : Real) b a := by
    exact basisInvMetric_symm (I := I) (S.base.metric (t : Real)) x basis
  have hentry := matrixInvDerivEntry
    (Idx := Idx) (gInv := gInv (t : Real)) (ric := ric) hsymm i j
  refine (hProj.congr_deriv ?_).congr ?_ ?_
  · simpa [dInv, InvG, Gdot, hInverse, ContinuousLinearMap.mulLeftRight_apply,
      gInv, ric] using hentry
  · intro s _hs
    rw [hInverse s]
    simp [gInv, sum_mul_pi_single]
  · rw [hInverse (t : Real)]
    simp [gInv, sum_mul_pi_single]

end DifferentialGeometry.PDE.RicciFlow
