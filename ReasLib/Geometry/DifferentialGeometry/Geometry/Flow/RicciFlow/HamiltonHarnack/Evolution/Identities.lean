/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Evolution.Components
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Evolution.Commutators
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.HeatEquation
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.HamiltonEquation
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.LeviCivita.Curvature.DifferentiatedSecondBianchi

/-! # Ricci flow identities in an orthonormal frame -/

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

theorem HamiltonHarnack.metricNablaRm04Field_eq_nablaRm04Field
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) :
    metricNablaRm04Field (I := I) (S.base.metric t) =
      nablaRm04Field (I := I) S t := by
  exact totalNabla0SRealizes_unique
    (metricNabla0S_realizes (S.base.metric t) (metricRm04 (S.base.metric t)))
    (by
      simpa [SolutionFamily.connection, SolutionFamily.rm04, metricCov] using
        (nablaRm04Field_realizes (I := I) S t))

theorem HamiltonHarnack.hamiltonNablaRawRicciReactionComponent_of_solution
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric t).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (a b c : Fin n) :
    metricNablaRicciTimeDerivativeField (I := I) (S.base.metric t) x
          (vec3 (I := I) (basis a) (basis b) (basis c)) -
        covariantDerivativeRoughLaplacianComponents
          (fun e f d (slots : Fin 2 -> Fin n) =>
            metricNabla3RicField (I := I) (S.base.metric t) x
              (Fin.cons (basis e)
                (Fin.cons (basis f)
                  (Fin.cons (basis d) (fun r => basis (slots r))))))
          a (fun q : Fin 2 => if q = 0 then b else c) =
      hamiltonNablaRawRicciReactionComponent
        (fun i j k l => S.base.rm04 t x
          (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
        (fun i j k l m => nablaRm04Field (I := I) S t x
          (vec5 (I := I) (basis i) (basis j) (basis k) (basis l) (basis m)))
        (fun i j => metricRicci (I := I) (M := M) (S.base.metric t) x
          (vec2 (I := I) (basis i) (basis j)))
        (fun i j k => metricNablaRic (I := I) (M := M) (S.base.metric t) x
          (vec3 (I := I) (basis i) (basis j) (basis k))) a b c := by
  have hExpanded := congrArg
    (fun A : Tensor0SField (𝕜 := Real) (E := E) (H := H)
        (I := I) (M := M) (n := (∞ : WithTop ℕ∞)) 3 =>
      A x (vec3 (I := I) (basis a) (basis b) (basis c)))
    (metricNablaRicciTimeDerivativeExpandedField_eq
      (I := I) (S.base.metric t))
  simp only [metricNablaRicciTimeDerivativeExpandedField,
    ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.coe_smul,
    Pi.smul_apply, Tensor0SSpace.add_apply, Tensor0SSpace.smul_apply,
    smul_eq_mul] at hExpanded
  have hRough := metricNablaRoughRicciField_apply_orthonormal
    (I := I) (S.base.metric t) basis horth a b c
  have hSquare := hamiltonNablaRicciSquareField_apply_orthonormal
    (I := I) (S.base.metric t) basis horth a b c
  have hCurvature := hamiltonNablaCurvatureRicciField_apply_orthonormal
    (I := I) (S.base.metric t) basis horth a b c
  rw [metricNablaRm04Field_eq_nablaRm04Field (I := I) S t] at hCurvature
  rw [hRough, hSquare, hCurvature] at hExpanded
  have hTrace :
      covariantDerivativeRoughLaplacianComponents
          (fun e f d (slots : Fin 2 -> Fin n) =>
            metricNabla3RicField (I := I) (S.base.metric t) x
              (Fin.cons (basis e)
                (Fin.cons (basis f)
                  (Fin.cons (basis d) (fun r => basis (slots r))))))
          a (fun q : Fin 2 => if q = 0 then b else c) =
        ∑ e : Fin n, metricNabla3RicField (I := I) (S.base.metric t) x
          (vec5 (I := I) (basis a) (basis e) (basis e) (basis b) (basis c)) := by
    rw [covariantDerivativeRoughLaplacianComponents]
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    funext q
    fin_cases q <;> rfl
  rw [hTrace, hamiltonNablaRawRicciReactionComponent]
  simp only [SolutionFamily.rm04]
  linear_combination -hExpanded

private theorem metricRicci_nabla20SRealizesAt
    [T2Space M]
    (g : SmoothRiemannianMetric I M) (x : M) :
    Nabla20SRealizesAt (I := I) 2
      (metricCov (I := I) (M := M) g)
      (metricRicci (I := I) (M := M) g)
      (metricNablaRic (I := I) (M := M) g) x
      (metricNabla2Ric (I := I) (M := M) g x) := by
  let cov := metricCov (I := I) (M := M) g
  let Ric := metricRicci (I := I) (M := M) g
  let D1 := metricNablaRic (I := I) (M := M) g
  let D2 := metricNabla2Ric (I := I) (M := M) g
  have h1 : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 cov Ric D1 :=
    metricNabla0S_realizes g _
  have h2 : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 3 cov D1 D2 :=
    metricNabla0S_realizes g _
  have h1' : Nabla0SSectionRealizes (I := I) 2 cov Ric D1 := by
    intro y X slots
    exact h1 X y slots
  exact ⟨by simpa [cov, Ric, D1] using h1', fun X slots => h2 X x slots⟩

private theorem metricNablaRic_nabla20SRealizesAt
    [T2Space M]
    (g : SmoothRiemannianMetric I M) (x : M) :
    Nabla20SRealizesAt (I := I) 3
      (metricCov (I := I) (M := M) g)
      (metricNablaRic (I := I) (M := M) g)
      (metricNabla2Ric (I := I) (M := M) g) x
      (metricNabla3RicField (I := I) g x) := by
  let cov := metricCov (I := I) (M := M) g
  let D1 := metricNablaRic (I := I) (M := M) g
  let D2 := metricNabla2Ric (I := I) (M := M) g
  let D3 := metricNabla3RicField (I := I) g
  have h2 : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 3 cov D1 D2 :=
    metricNabla0S_realizes g _
  have h3 : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 4 cov D2 D3 :=
    metricNabla0S_realizes g _
  have h2' : Nabla0SSectionRealizes (I := I) 3 cov D1 D2 := by
    intro y X slots
    exact h2 X y slots
  exact ⟨by simpa [cov, D1, D2] using h2', fun X slots => h3 X x slots⟩

private theorem hamiltonPField_nabla20SRealizesAt
    [T2Space M]
    (g : SmoothRiemannianMetric I M) (x : M) :
    Nabla20SRealizesAt (I := I) 3
      (metricCov (I := I) (M := M) g)
      (hamiltonPField (I := I) g)
      (hamiltonNablaPField (I := I) g) x
      (hamiltonNabla2PField (I := I) g x) := by
  have h1 : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 3 (metricCov (I := I) (M := M) g)
      (hamiltonPField (I := I) g) (hamiltonNablaPField (I := I) g) :=
    metricNabla0S_realizes g _
  have h2 : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 4 (metricCov (I := I) (M := M) g)
      (hamiltonNablaPField (I := I) g) (hamiltonNabla2PField (I := I) g) :=
    metricNabla0S_realizes g _
  exact ⟨fun y X slots => h1 X y slots, fun X slots => h2 X x slots⟩

private theorem hamiltonNablaPField_nabla20SRealizesAt
    [T2Space M]
    (g : SmoothRiemannianMetric I M) (x : M) :
    Nabla20SRealizesAt (I := I) 4
      (metricCov (I := I) (M := M) g)
      (hamiltonNablaPField (I := I) g)
      (hamiltonNabla2PField (I := I) g) x
      (hamiltonNabla3PField (I := I) g x) := by
  have h2 : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 4 (metricCov (I := I) (M := M) g)
      (hamiltonNablaPField (I := I) g) (hamiltonNabla2PField (I := I) g) :=
    metricNabla0S_realizes g _
  have h3 : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 5 (metricCov (I := I) (M := M) g)
      (hamiltonNabla2PField (I := I) g) (hamiltonNabla3PField (I := I) g) :=
    metricNabla0S_realizes g _
  exact ⟨fun y X slots => h2 X y slots, fun X slots => h3 X x slots⟩

private theorem hamiltonPField_ricciIdentityAt_of_solution
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) :
    Tensor0SRicciIdentityAt (I := I) (S.base.rm13 (t : Real))
      (hamiltonPField (I := I) (S.base.metric (t : Real)) x)
      (hamiltonNabla2PField (I := I) (S.base.metric (t : Real)) x) := by
  let g := S.base.metric (t : Real)
  let cov := S.family.connection (t : Real)
  have hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      cov (1 : WithTop ℕ∞) := connSmoothOfSolution (I := I) S (t : Real)
  have htor : cov.torsion x = 0 := by
    have htf :=
      DifferentialGeometry.Geometry.Connection.torsionFree_of_isLeviCivita
        (I := I) (lcAt_regular (I := I) S t)
    simpa [DifferentialGeometry.Geometry.Connection.IsTorsionFreeAt, cov] using htf x
  exact tensor0S_ricciIdentity_of_torsionFree
    (I := I) cov hcov (S.base.rm13 (t : Real))
    (hamiltonPField (I := I) g)
    (hamiltonNablaPField (I := I) g)
    (hamiltonPField (I := I) g x)
    (hamiltonNablaPField (I := I) g x)
    (hamiltonNabla2PField (I := I) g x)
    (rm13OfSolution (I := I) S (t : Real)) rfl rfl
    (by simpa [g, cov, SolutionFamily.connection, metricCov] using
      hamiltonPField_nabla20SRealizesAt (I := I) g x) htor

private theorem hamiltonNablaPField_ricciIdentityAt_of_solution
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) :
    Tensor0SRicciIdentityAt (I := I) (S.base.rm13 (t : Real))
      (hamiltonNablaPField (I := I) (S.base.metric (t : Real)) x)
      (hamiltonNabla3PField (I := I) (S.base.metric (t : Real)) x) := by
  let g := S.base.metric (t : Real)
  let cov := S.family.connection (t : Real)
  have hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      cov (1 : WithTop ℕ∞) := connSmoothOfSolution (I := I) S (t : Real)
  have htor : cov.torsion x = 0 := by
    have htf :=
      DifferentialGeometry.Geometry.Connection.torsionFree_of_isLeviCivita
        (I := I) (lcAt_regular (I := I) S t)
    simpa [DifferentialGeometry.Geometry.Connection.IsTorsionFreeAt, cov] using htf x
  exact tensor0S_ricciIdentity_of_torsionFree
    (I := I) cov hcov (S.base.rm13 (t : Real))
    (hamiltonNablaPField (I := I) g)
    (hamiltonNabla2PField (I := I) g)
    (hamiltonNablaPField (I := I) g x)
    (hamiltonNabla2PField (I := I) g x)
    (hamiltonNabla3PField (I := I) g x)
    (rm13OfSolution (I := I) S (t : Real)) rfl rfl
    (by simpa [g, cov, SolutionFamily.connection, metricCov] using
      hamiltonNablaPField_nabla20SRealizesAt (I := I) g x) htor

private theorem metricRicci_ricciIdentityAt_of_solution
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) :
    Tensor0SRicciIdentityAt (I := I) (S.base.rm13 (t : Real))
      (metricRicci (I := I) (M := M) (S.base.metric (t : Real)) x)
      (metricNabla2Ric (I := I) (M := M) (S.base.metric (t : Real)) x) := by
  let g := S.base.metric (t : Real)
  let cov := S.family.connection (t : Real)
  have hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      cov (1 : WithTop ℕ∞) := connSmoothOfSolution (I := I) S (t : Real)
  have htor : cov.torsion x = 0 := by
    have htf :=
      DifferentialGeometry.Geometry.Connection.torsionFree_of_isLeviCivita
        (I := I) (lcAt_regular (I := I) S t)
    simpa [DifferentialGeometry.Geometry.Connection.IsTorsionFreeAt, cov] using htf x
  exact tensor0S_ricciIdentity_of_torsionFree
    (I := I) cov hcov (S.base.rm13 (t : Real))
    (metricRicci (I := I) (M := M) g)
    (metricNablaRic (I := I) (M := M) g)
    (metricRicci (I := I) (M := M) g x)
    (metricNablaRic (I := I) (M := M) g x)
    (metricNabla2Ric (I := I) (M := M) g x)
    (rm13OfSolution (I := I) S (t : Real)) rfl rfl
    (by simpa [g, cov, SolutionFamily.connection, metricCov] using
      metricRicci_nabla20SRealizesAt (I := I) g x) htor

private theorem metricNablaRic_ricciIdentityAt_of_solution
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) :
    Tensor0SRicciIdentityAt (I := I) (S.base.rm13 (t : Real))
      (metricNablaRic (I := I) (M := M) (S.base.metric (t : Real)) x)
      (metricNabla3RicField (I := I) (S.base.metric (t : Real)) x) := by
  let g := S.base.metric (t : Real)
  let cov := S.family.connection (t : Real)
  have hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      cov (1 : WithTop ℕ∞) := connSmoothOfSolution (I := I) S (t : Real)
  have htor : cov.torsion x = 0 := by
    have htf :=
      DifferentialGeometry.Geometry.Connection.torsionFree_of_isLeviCivita
        (I := I) (lcAt_regular (I := I) S t)
    simpa [DifferentialGeometry.Geometry.Connection.IsTorsionFreeAt, cov] using htf x
  exact tensor0S_ricciIdentity_of_torsionFree
    (I := I) cov hcov (S.base.rm13 (t : Real))
    (metricNablaRic (I := I) (M := M) g)
    (metricNabla2Ric (I := I) (M := M) g)
    (metricNablaRic (I := I) (M := M) g x)
    (metricNabla2Ric (I := I) (M := M) g x)
    (metricNabla3RicField (I := I) g x)
    (rm13OfSolution (I := I) S (t : Real)) rfl rfl
    (by simpa [g, cov, SolutionFamily.connection, metricCov] using
      metricNablaRic_nabla20SRealizesAt (I := I) g x) htor

theorem differentiatedRicciIdentityComponents_of_solution
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric (t : Real)).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0) :
    differentiatedTensorRicciIdentityComponents
      (fun a b c d => S.base.rm04 (t : Real) x
        (vec4 (I := I) (basis a) (basis b) (basis c) (basis d)))
      (fun e a b c d => nablaRm04Field (I := I) S (t : Real) x
        (vec5 (I := I) (basis e) (basis a) (basis b) (basis c) (basis d)))
      (fun slots => metricRicci (I := I) (M := M)
        (S.base.metric (t : Real)) x (fun r => basis (slots r)))
      (fun e slots => metricNablaRic (I := I) (M := M)
        (S.base.metric (t : Real)) x
          (Fin.cons (basis e) (fun r => basis (slots r))))
      (fun e a b slots => metricNabla3RicField (I := I)
        (S.base.metric (t : Real)) x
          (Fin.cons (basis e)
            (Fin.cons (basis a) (Fin.cons (basis b)
              (fun r => basis (slots r)))))) := by
  let g := S.base.metric (t : Real)
  have hDA : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 (S.family.connection (t : Real))
      (metricRicci (I := I) (M := M) g)
      (metricNablaRic (I := I) (M := M) g) :=
    metricNabla0S_realizes g _
  have hD3 : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 4 (S.family.connection (t : Real))
      (metricNabla2Ric (I := I) (M := M) g)
      (metricNabla3RicField (I := I) g) :=
    metricNabla0S_realizes g _
  have hOutput : Rm04OutputSkewAt (I := I) (S.base.rm04 (t : Real) x) :=
    rm04OutputSkew_regular (I := I) S S.base.rm13 S.base.rm04
      (fun tau => rm13OfSolution (I := I) S (tau : Real))
      (fun tau y => solution_rm04LowersRm13At (I := I) S (tau : Real) y) t x
  have hNablaSymm : NablaRmSymmAt (I := I)
      (nablaRm04Field (I := I) S (t : Real) x) := by
    simpa [nablaRm04Field, SolutionOn.family, SolutionFamily.connection,
      SolutionFamily.rm04, metricCov, metricRm04,
      DifferentialGeometry.Geometry.Curvature.metricCov,
      DifferentialGeometry.Geometry.Curvature.metricRm04] using
      (DifferentialGeometry.Geometry.Connection.levi_civita_covariant_riemann_symmetries
        (I := I) (M := M) g (x := x))
  exact differentiatedTensorRicciIdentityComponents_of_orthonormalBasis
    (I := I) S t x basis horth
    (metricRicci (I := I) (M := M) g)
    (metricNablaRic (I := I) (M := M) g)
    (metricNabla2Ric (I := I) (M := M) g)
    (metricNabla3RicField (I := I) g) hDA hD3
    (fun y => metricRicci_ricciIdentityAt_of_solution (I := I) S t y)
    (fun a b c d => hOutput (basis a) (basis b) (basis c) (basis d))
    (fun e a b c d => hNablaSymm.1
      (basis e) (basis a) (basis b) (basis c) (basis d))

theorem gradientRicciIdentityComponents_of_solution
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric (t : Real)).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0) :
    tensorGradientRicciIdentityComponents
      (fun a b c d => S.base.rm04 (t : Real) x
        (vec4 (I := I) (basis a) (basis b) (basis c) (basis d)))
      (fun e slots => metricNablaRic (I := I) (M := M)
        (S.base.metric (t : Real)) x
          (Fin.cons (basis e) (fun r => basis (slots r))))
      (fun e f d slots => metricNabla3RicField (I := I)
        (S.base.metric (t : Real)) x
          (Fin.cons (basis e)
            (Fin.cons (basis f) (Fin.cons (basis d)
              (fun r => basis (slots r)))))) := by
  have hOutput : Rm04OutputSkewAt (I := I) (S.base.rm04 (t : Real) x) :=
    rm04OutputSkew_regular (I := I) S S.base.rm13 S.base.rm04
      (fun tau => rm13OfSolution (I := I) S (tau : Real))
      (fun tau y => solution_rm04LowersRm13At (I := I) S (tau : Real) y) t x
  exact tensorGradientRicciIdentityComponents_of_orthonormalBasis
    (I := I) (S.base.metric (t : Real)) (S.base.rm13 (t : Real))
    (S.base.rm04 (t : Real) x)
    (solution_rm04LowersRm13At (I := I) S (t : Real) x)
    basis horth
    (metricNablaRic (I := I) (M := M) (S.base.metric (t : Real)) x)
    (metricNabla3RicField (I := I) (S.base.metric (t : Real)) x)
    (metricNablaRic_ricciIdentityAt_of_solution (I := I) S t x)
    (fun a b c d => hOutput (basis a) (basis b) (basis c) (basis d))

private theorem differentiatedHamiltonPIdentityComponents_of_solution
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric (t : Real)).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0) :
    differentiatedTensorRicciIdentityComponents
      (fun a b c d => S.base.rm04 (t : Real) x
        (vec4 (I := I) (basis a) (basis b) (basis c) (basis d)))
      (fun e a b c d => nablaRm04Field (I := I) S (t : Real) x
        (vec5 (I := I) (basis e) (basis a) (basis b) (basis c) (basis d)))
      (fun slots => hamiltonPField (I := I) (S.base.metric (t : Real)) x
        (fun r => basis (slots r)))
      (fun e slots => hamiltonNablaPField (I := I) (S.base.metric (t : Real)) x
        (Fin.cons (basis e) (fun r => basis (slots r))))
      (fun e a b slots => hamiltonNabla3PField
        (I := I) (S.base.metric (t : Real)) x
          (Fin.cons (basis e)
            (Fin.cons (basis a) (Fin.cons (basis b)
              (fun r => basis (slots r)))))) := by
  have hDA : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 3 (S.family.connection (t : Real))
      (hamiltonPField (I := I) (S.base.metric (t : Real)))
      (hamiltonNablaPField (I := I) (S.base.metric (t : Real))) :=
    metricNabla0S_realizes (S.base.metric (t : Real)) _
  have hD3 : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 5 (S.family.connection (t : Real))
      (hamiltonNabla2PField (I := I) (S.base.metric (t : Real)))
      (hamiltonNabla3PField (I := I) (S.base.metric (t : Real))) :=
    metricNabla0S_realizes (S.base.metric (t : Real)) _
  have hOutput : Rm04OutputSkewAt (I := I) (S.base.rm04 (t : Real) x) :=
    rm04OutputSkew_regular (I := I) S S.base.rm13 S.base.rm04
      (fun tau => rm13OfSolution (I := I) S (tau : Real))
      (fun tau y => solution_rm04LowersRm13At (I := I) S (tau : Real) y) t x
  have hNablaSymm : NablaRmSymmAt (I := I)
      (nablaRm04Field (I := I) S (t : Real) x) := by
    simpa [nablaRm04Field, SolutionOn.family, SolutionFamily.connection,
      SolutionFamily.rm04, metricCov, metricRm04,
      DifferentialGeometry.Geometry.Curvature.metricCov,
      DifferentialGeometry.Geometry.Curvature.metricRm04] using
      (DifferentialGeometry.Geometry.Connection.levi_civita_covariant_riemann_symmetries
        (I := I) (M := M) (S.base.metric (t : Real)) (x := x))
  exact differentiatedTensorRicciIdentityComponents_of_orthonormalBasis
    (I := I) S t x basis horth
    (hamiltonPField (I := I) (S.base.metric (t : Real)))
    (hamiltonNablaPField (I := I) (S.base.metric (t : Real)))
    (hamiltonNabla2PField (I := I) (S.base.metric (t : Real)))
    (hamiltonNabla3PField (I := I) (S.base.metric (t : Real))) hDA hD3
    (fun y => hamiltonPField_ricciIdentityAt_of_solution (I := I) S t y)
    (fun a b c d => hOutput (basis a) (basis b) (basis c) (basis d))
    (fun e a b c d => hNablaSymm.1
      (basis e) (basis a) (basis b) (basis c) (basis d))

private theorem gradientHamiltonPIdentityComponents_of_solution
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric (t : Real)).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0) :
    tensorGradientRicciIdentityComponents
      (fun a b c d => S.base.rm04 (t : Real) x
        (vec4 (I := I) (basis a) (basis b) (basis c) (basis d)))
      (fun e slots => hamiltonNablaPField (I := I) (S.base.metric (t : Real)) x
        (Fin.cons (basis e) (fun r => basis (slots r))))
      (fun e f d slots => hamiltonNabla3PField
        (I := I) (S.base.metric (t : Real)) x
          (Fin.cons (basis e)
            (Fin.cons (basis f) (Fin.cons (basis d)
              (fun r => basis (slots r)))))) := by
  have hOutput : Rm04OutputSkewAt (I := I) (S.base.rm04 (t : Real) x) :=
    rm04OutputSkew_regular (I := I) S S.base.rm13 S.base.rm04
      (fun tau => rm13OfSolution (I := I) S (tau : Real))
      (fun tau y => solution_rm04LowersRm13At (I := I) S (tau : Real) y) t x
  exact tensorGradientRicciIdentityComponents_of_orthonormalBasis
    (I := I) (S.base.metric (t : Real)) (S.base.rm13 (t : Real))
    (S.base.rm04 (t : Real) x)
    (solution_rm04LowersRm13At (I := I) S (t : Real) x)
    basis horth
    (hamiltonNablaPField (I := I) (S.base.metric (t : Real)) x)
    (hamiltonNabla3PField (I := I) (S.base.metric (t : Real)) x)
    (hamiltonNablaPField_ricciIdentityAt_of_solution (I := I) S t x)
    (fun a b c d => hOutput (basis a) (basis b) (basis c) (basis d))

private theorem curvatureSecondDerivativeCommutatorComponents_of_solution
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric (t : Real)).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0) :
    covariantTensorSecondDerivativeCommutatorComponents
      (fun a b c d => S.base.rm04 (t : Real) x
        (vec4 (I := I) (basis a) (basis b) (basis c) (basis d)))
      (fun slots => S.base.rm04 (t : Real) x (fun r => basis (slots r)))
      (fun a b slots => nablaKRm04Field (I := I) S (t : Real) 2 x
        (Fin.cons (basis a) (Fin.cons (basis b)
          (fun r => basis (slots r))))) := by
  have hOutput : Rm04OutputSkewAt (I := I) (S.base.rm04 (t : Real) x) :=
    rm04OutputSkew_regular (I := I) S S.base.rm13 S.base.rm04
      (fun tau => rm13OfSolution (I := I) S (tau : Real))
      (fun tau y => solution_rm04LowersRm13At (I := I) S (tau : Real) y) t x
  exact covariantTensorSecondDerivativeCommutatorComponents_of_orthonormalBasis
    (I := I) (S.base.metric (t : Real)) (S.base.rm13 (t : Real))
    (S.base.rm04 (t : Real) x)
    (solution_rm04LowersRm13At (I := I) S (t : Real) x)
    basis horth (S.base.rm04 (t : Real) x)
    (nablaKRm04Field (I := I) S (t : Real) 2 x)
    (nablaKRm04_ricciIdentityAt (I := I) S t 0 x)
    (fun a b c d => hOutput (basis a) (basis b) (basis c) (basis d))

def HamiltonHarnack.hamiltonRmComponentOfSolution
    [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x)) :
    Fin n -> Fin n -> Fin n -> Fin n -> Real :=
  fun i j k l => S.base.rm04 t x
    (vec4 (I := I) (basis i) (basis j) (basis k) (basis l))

noncomputable def HamiltonHarnack.hamiltonRicciComponentOfSolution
    [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x)) :
    Fin n -> Fin n -> Real :=
  fun i j => metricRicci (I := I) (M := M) (S.base.metric t) x
    (vec2 (I := I) (basis i) (basis j))

noncomputable def HamiltonHarnack.hamiltonNablaRmComponentOfSolution
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x)) :
    Fin n -> Fin n -> Fin n -> Fin n -> Fin n -> Real :=
  fun i j k l m => nablaRm04Field (I := I) S t x
    (vec5 (I := I) (basis i) (basis j) (basis k) (basis l) (basis m))

noncomputable def HamiltonHarnack.hamiltonNablaRicciComponentOfSolution
    [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x)) :
    Fin n -> Fin n -> Fin n -> Real :=
  fun i j k => metricNablaRic (I := I) (M := M) (S.base.metric t) x
    (vec3 (I := I) (basis i) (basis j) (basis k))

noncomputable def HamiltonHarnack.hamiltonNablaRicciTimeComponentOfSolution
    [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x)) :
    Fin n -> Fin n -> Fin n -> Real :=
  fun i j k => metricNablaRicciTimeDerivativeField (I := I) (S.base.metric t) x
    (vec3 (I := I) (basis i) (basis j) (basis k))

noncomputable def HamiltonHarnack.hamiltonNablaPTimeComponentOfSolution
    [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x)) :
    Fin n -> Fin n -> Fin n -> Fin n -> Real :=
  fun i j k l => hamiltonNablaPTimeDerivativeField (I := I)
    (S.base.metric t) x (vec4 (I := I) (basis i) (basis j) (basis k) (basis l))

noncomputable def HamiltonHarnack.hamiltonNabla3RicciComponentOfSolution
    [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x)) :
    Fin n -> Fin n -> Fin n -> Fin n -> Fin n -> Real :=
  fun i j k l m => metricNabla3RicField (I := I) (S.base.metric t) x
    (vec5 (I := I) (basis i) (basis j) (basis k) (basis l) (basis m))

noncomputable def HamiltonHarnack.hamiltonNabla2RmComponentOfSolution
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x)) :
    Fin n -> Fin n -> Fin n -> Fin n -> Fin n -> Fin n -> Real :=
  fun i j k l m p => nablaKRm04Field (I := I) S t 2 x
    (Fin.cons (basis i)
      (vec5 (I := I) (basis j) (basis k) (basis l) (basis m) (basis p)))

noncomputable def HamiltonHarnack.hamiltonNablaPComponentOfSolution
    [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x)) :
    Fin n -> Fin n -> Fin n -> Fin n -> Real :=
  fun i j k l => hamiltonNablaPField (I := I) (S.base.metric t) x
    (vec4 (I := I) (basis i) (basis j) (basis k) (basis l))

noncomputable def HamiltonHarnack.hamiltonNabla3PComponentOfSolution
    [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x)) :
    Fin n -> Fin n -> Fin n -> Fin n -> Fin n -> Fin n -> Real :=
  fun i j k l m p => hamiltonNabla3PField (I := I) (S.base.metric t) x
    (Fin.cons (basis i)
      (vec5 (I := I) (basis j) (basis k) (basis l) (basis m) (basis p)))

noncomputable def HamiltonHarnack.hamiltonDivPComponentOfSolution
    [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x)) :
    Fin n -> Fin n -> Real :=
  fun i j => ∑ k : Fin n,
    hamiltonNablaPComponentOfSolution (I := I) S t x basis k k i j

theorem HamiltonHarnack.hamiltonDivPComponentOfSolution_eq_hamiltonDivPAt_orthonormal
    [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric t).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (a b : Fin n) :
    hamiltonDivPComponentOfSolution (I := I) S t x basis a b =
      hamiltonDivPAt (I := I) (S.base.metric t) x
        (vec2 (I := I) (basis a) (basis b)) := by
  have hinv := metricInverseInBasis_of_orthonormal
    (I := I) (S.base.metric t) basis horth
  rw [hamiltonDivPAt_apply (I := I) (S.base.metric t) basis
      (fun i j => if i = j then (1 : Real) else 0) hinv
      (basis a) (basis b)]
  unfold hamiltonDivPComponentOfSolution hamiltonNablaPComponentOfSolution
  simp_rw [hamiltonNablaPField_apply]
  simp only [Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [metricNabla2Ric_last_two_symm (I := I) (M := M)]

theorem HamiltonHarnack.hamilton_nabla_P_components_skew_of_solution
    [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x)) :
    forall d a b c,
      hamiltonNablaPComponentOfSolution (I := I) S t x basis d a b c =
        -hamiltonNablaPComponentOfSolution (I := I) S t x basis d b a c := by
  intro d a b c
  simp only [hamiltonNablaPComponentOfSolution]
  rw [hamiltonNablaPField_apply, hamiltonNablaPField_apply]
  ring

theorem HamiltonHarnack.hamilton_differentiated_P_identity_components_of_solution
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric (t : Real)).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0) :
    differentiatedTensorRicciIdentityComponents
      (hamiltonRmComponentOfSolution (I := I) S (t : Real) x basis)
      (hamiltonNablaRmComponentOfSolution (I := I) S (t : Real) x basis)
      (fun slots : Fin 3 -> Fin n => hamiltonPComponent
        (hamiltonNablaRicciComponentOfSolution
          (I := I) S (t : Real) x basis) (slots 0) (slots 1) (slots 2))
      (fun e (slots : Fin 3 -> Fin n) => hamiltonNablaPComponentOfSolution
        (I := I) S (t : Real) x basis e (slots 0) (slots 1) (slots 2))
      (fun e f d (slots : Fin 3 -> Fin n) => hamiltonNabla3PComponentOfSolution
        (I := I) S (t : Real) x basis e f d (slots 0) (slots 1) (slots 2)) := by
  have hR :
      hamiltonRmComponentOfSolution (I := I) S (t : Real) x basis =
        (fun a b c d => S.base.rm04 (t : Real) x
          (vec4 (I := I) (basis a) (basis b) (basis c) (basis d))) := rfl
  have hNablaR :
      hamiltonNablaRmComponentOfSolution (I := I) S (t : Real) x basis =
        (fun e a b c d => nablaRm04Field (I := I) S (t : Real) x
          (vec5 (I := I) (basis e) (basis a) (basis b) (basis c) (basis d))) := rfl
  have hP :
      (fun slots : Fin 3 -> Fin n => hamiltonPComponent
        (hamiltonNablaRicciComponentOfSolution
          (I := I) S (t : Real) x basis) (slots 0) (slots 1) (slots 2)) =
        (fun slots : Fin 3 -> Fin n =>
          hamiltonPField (I := I) (S.base.metric (t : Real)) x
            (fun r => basis (slots r))) := by
    funext slots
    have hslots : (fun r : Fin 3 => basis (slots r)) =
        vec3 (I := I) (basis (slots 0)) (basis (slots 1)) (basis (slots 2)) := by
      funext q
      fin_cases q <;> rfl
    rw [hslots, hamiltonPField_apply, hamiltonPAt_apply]
    rfl
  have hNablaP :
      (fun e (slots : Fin 3 -> Fin n) => hamiltonNablaPComponentOfSolution
        (I := I) S (t : Real) x basis e (slots 0) (slots 1) (slots 2)) =
        (fun e (slots : Fin 3 -> Fin n) =>
          hamiltonNablaPField (I := I) (S.base.metric (t : Real)) x
            (Fin.cons (basis e) (fun r => basis (slots r)))) := by
    funext e slots
    simp only [hamiltonNablaPComponentOfSolution]
    congr 1
    funext q
    fin_cases q <;> rfl
  have hD3P :
      (fun e f d (slots : Fin 3 -> Fin n) => hamiltonNabla3PComponentOfSolution
        (I := I) S (t : Real) x basis e f d (slots 0) (slots 1) (slots 2)) =
        (fun e f d (slots : Fin 3 -> Fin n) =>
          hamiltonNabla3PField (I := I) (S.base.metric (t : Real)) x
            (Fin.cons (basis e)
              (Fin.cons (basis f) (Fin.cons (basis d)
                (fun r => basis (slots r)))))) := by
    funext e f d slots
    simp only [hamiltonNabla3PComponentOfSolution]
    congr 1
    funext q
    fin_cases q <;> rfl
  rw [hR, hNablaR, hP, hNablaP, hD3P]
  exact differentiatedHamiltonPIdentityComponents_of_solution
    (I := I) S t x basis horth

theorem HamiltonHarnack.hamilton_gradient_P_identity_components_of_solution
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric (t : Real)).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0) :
    tensorGradientRicciIdentityComponents
      (hamiltonRmComponentOfSolution (I := I) S (t : Real) x basis)
      (fun e (slots : Fin 3 -> Fin n) => hamiltonNablaPComponentOfSolution
        (I := I) S (t : Real) x basis e (slots 0) (slots 1) (slots 2))
      (fun e f d (slots : Fin 3 -> Fin n) => hamiltonNabla3PComponentOfSolution
        (I := I) S (t : Real) x basis e f d (slots 0) (slots 1) (slots 2)) := by
  have hR :
      hamiltonRmComponentOfSolution (I := I) S (t : Real) x basis =
        (fun a b c d => S.base.rm04 (t : Real) x
          (vec4 (I := I) (basis a) (basis b) (basis c) (basis d))) := rfl
  have hNablaP :
      (fun e (slots : Fin 3 -> Fin n) => hamiltonNablaPComponentOfSolution
        (I := I) S (t : Real) x basis e (slots 0) (slots 1) (slots 2)) =
        (fun e (slots : Fin 3 -> Fin n) =>
          hamiltonNablaPField (I := I) (S.base.metric (t : Real)) x
            (Fin.cons (basis e) (fun r => basis (slots r)))) := by
    funext e slots
    simp only [hamiltonNablaPComponentOfSolution]
    congr 1
    funext q
    fin_cases q <;> rfl
  have hD3P :
      (fun e f d (slots : Fin 3 -> Fin n) => hamiltonNabla3PComponentOfSolution
        (I := I) S (t : Real) x basis e f d (slots 0) (slots 1) (slots 2)) =
        (fun e f d (slots : Fin 3 -> Fin n) =>
          hamiltonNabla3PField (I := I) (S.base.metric (t : Real)) x
            (Fin.cons (basis e)
              (Fin.cons (basis f) (Fin.cons (basis d)
                (fun r => basis (slots r)))))) := by
    funext e f d slots
    simp only [hamiltonNabla3PComponentOfSolution]
    congr 1
    funext q
    fin_cases q <;> rfl
  rw [hR, hNablaP, hD3P]
  exact gradientHamiltonPIdentityComponents_of_solution
    (I := I) S t x basis horth

theorem HamiltonHarnack.hamilton_curvature_second_derivative_commutator_components_of_solution
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric (t : Real)).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0) :
    covariantTensorSecondDerivativeCommutatorComponents
      (hamiltonRmComponentOfSolution (I := I) S (t : Real) x basis)
      (fun slots : Fin 4 -> Fin n =>
        hamiltonRmComponentOfSolution (I := I) S (t : Real) x basis
          (slots 0) (slots 1) (slots 2) (slots 3))
      (fun a b (slots : Fin 4 -> Fin n) =>
        hamiltonNabla2RmComponentOfSolution (I := I) S (t : Real) x basis
          a b (slots 0) (slots 1) (slots 2) (slots 3)) := by
  have hR :
      hamiltonRmComponentOfSolution (I := I) S (t : Real) x basis =
        (fun a b c d => S.base.rm04 (t : Real) x
          (vec4 (I := I) (basis a) (basis b) (basis c) (basis d))) := rfl
  have hA :
      (fun slots : Fin 4 -> Fin n =>
        hamiltonRmComponentOfSolution (I := I) S (t : Real) x basis
          (slots 0) (slots 1) (slots 2) (slots 3)) =
        (fun slots : Fin 4 -> Fin n =>
          S.base.rm04 (t : Real) x (fun r => basis (slots r))) := by
    funext slots
    simp only [hamiltonRmComponentOfSolution]
    congr 1
    funext q
    fin_cases q <;> rfl
  have hD2 :
      (fun a b (slots : Fin 4 -> Fin n) =>
        hamiltonNabla2RmComponentOfSolution (I := I) S (t : Real) x basis
          a b (slots 0) (slots 1) (slots 2) (slots 3)) =
        (fun a b (slots : Fin 4 -> Fin n) =>
          nablaKRm04Field (I := I) S (t : Real) 2 x
            (Fin.cons (basis a) (Fin.cons (basis b)
              (fun r => basis (slots r))))) := by
    funext a b slots
    simp only [hamiltonNabla2RmComponentOfSolution]
    congr 1
    funext q
    fin_cases q <;> rfl
  rw [hA, hD2, hR]
  exact curvatureSecondDerivativeCommutatorComponents_of_solution
    (I := I) S t x basis horth

theorem HamiltonHarnack.hamilton_differentiated_ricci_identity_components_of_solution
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric (t : Real)).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0) :
    differentiatedTensorRicciIdentityComponents
      (hamiltonRmComponentOfSolution (I := I) S (t : Real) x basis)
      (hamiltonNablaRmComponentOfSolution (I := I) S (t : Real) x basis)
      (fun slots : Fin 2 -> Fin n => hamiltonRicciComponentOfSolution
        (I := I) S (t : Real) x basis (slots 0) (slots 1))
      (fun e (slots : Fin 2 -> Fin n) => hamiltonNablaRicciComponentOfSolution
        (I := I) S (t : Real) x basis e (slots 0) (slots 1))
      (fun e f d (slots : Fin 2 -> Fin n) => hamiltonNabla3RicciComponentOfSolution
        (I := I) S (t : Real) x basis e f d (slots 0) (slots 1)) := by
  have hR :
      hamiltonRmComponentOfSolution (I := I) S (t : Real) x basis =
        (fun a b c d => S.base.rm04 (t : Real) x
          (vec4 (I := I) (basis a) (basis b) (basis c) (basis d))) := rfl
  have hNablaR :
      hamiltonNablaRmComponentOfSolution (I := I) S (t : Real) x basis =
        (fun e a b c d => nablaRm04Field (I := I) S (t : Real) x
          (vec5 (I := I) (basis e) (basis a) (basis b) (basis c) (basis d))) := rfl
  have hRic :
      (fun slots : Fin 2 -> Fin n => hamiltonRicciComponentOfSolution
        (I := I) S (t : Real) x basis (slots 0) (slots 1)) =
        (fun slots : Fin 2 -> Fin n => metricRicci (I := I) (M := M)
          (S.base.metric (t : Real)) x (fun r => basis (slots r))) := by
    funext slots
    simp only [hamiltonRicciComponentOfSolution]
    congr 1
    funext q
    fin_cases q <;> rfl
  have hNablaRic :
      (fun e (slots : Fin 2 -> Fin n) => hamiltonNablaRicciComponentOfSolution
        (I := I) S (t : Real) x basis e (slots 0) (slots 1)) =
        (fun e (slots : Fin 2 -> Fin n) => metricNablaRic (I := I) (M := M)
          (S.base.metric (t : Real)) x
            (Fin.cons (basis e) (fun r => basis (slots r)))) := by
    funext e slots
    simp only [hamiltonNablaRicciComponentOfSolution]
    congr 1
    funext q
    fin_cases q <;> rfl
  have hD3 :
      (fun e f d (slots : Fin 2 -> Fin n) => hamiltonNabla3RicciComponentOfSolution
        (I := I) S (t : Real) x basis e f d (slots 0) (slots 1)) =
        (fun e f d (slots : Fin 2 -> Fin n) => metricNabla3RicField (I := I)
          (S.base.metric (t : Real)) x
            (Fin.cons (basis e)
              (Fin.cons (basis f) (Fin.cons (basis d)
                (fun r => basis (slots r)))))) := by
    funext e f d slots
    simp only [hamiltonNabla3RicciComponentOfSolution]
    congr 1
    funext q
    fin_cases q <;> rfl
  rw [hR, hNablaR, hRic, hNablaRic, hD3]
  exact differentiatedRicciIdentityComponents_of_solution (I := I) S t x basis horth

theorem HamiltonHarnack.hamilton_gradient_ricci_identity_components_of_solution
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric (t : Real)).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0) :
    tensorGradientRicciIdentityComponents
      (hamiltonRmComponentOfSolution (I := I) S (t : Real) x basis)
      (fun e (slots : Fin 2 -> Fin n) => hamiltonNablaRicciComponentOfSolution
        (I := I) S (t : Real) x basis e (slots 0) (slots 1))
      (fun e f d (slots : Fin 2 -> Fin n) => hamiltonNabla3RicciComponentOfSolution
        (I := I) S (t : Real) x basis e f d (slots 0) (slots 1)) := by
  have hR :
      hamiltonRmComponentOfSolution (I := I) S (t : Real) x basis =
        (fun a b c d => S.base.rm04 (t : Real) x
          (vec4 (I := I) (basis a) (basis b) (basis c) (basis d))) := rfl
  have hNablaRic :
      (fun e (slots : Fin 2 -> Fin n) => hamiltonNablaRicciComponentOfSolution
        (I := I) S (t : Real) x basis e (slots 0) (slots 1)) =
        (fun e (slots : Fin 2 -> Fin n) => metricNablaRic (I := I) (M := M)
          (S.base.metric (t : Real)) x
            (Fin.cons (basis e) (fun r => basis (slots r)))) := by
    funext e slots
    simp only [hamiltonNablaRicciComponentOfSolution]
    congr 1
    funext q
    fin_cases q <;> rfl
  have hD3 :
      (fun e f d (slots : Fin 2 -> Fin n) => hamiltonNabla3RicciComponentOfSolution
        (I := I) S (t : Real) x basis e f d (slots 0) (slots 1)) =
        (fun e f d (slots : Fin 2 -> Fin n) => metricNabla3RicField (I := I)
          (S.base.metric (t : Real)) x
            (Fin.cons (basis e)
              (Fin.cons (basis f) (Fin.cons (basis d)
                (fun r => basis (slots r)))))) := by
    funext e f d slots
    simp only [hamiltonNabla3RicciComponentOfSolution]
    congr 1
    funext q
    fin_cases q <;> rfl
  rw [hR, hNablaRic, hD3]
  exact gradientRicciIdentityComponents_of_solution (I := I) S t x basis horth

theorem HamiltonHarnack.hamilton_bianchi_trace_components_of_solution
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric t).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0) :
    SecondBianchiAt (I := I) (nablaRm04Field (I := I) S t x) ∧
      NablaRmSymmAt (I := I) (nablaRm04Field (I := I) S t x) ∧
        NablaRicTraceAt (I := I) basis
          (fun i j => if i = j then (1 : Real) else 0)
          (nablaRm04Field (I := I) S t x)
          (metricNablaRic (I := I) (M := M) (S.base.metric t) x) := by
  have hinv := metricInverseInBasis_of_orthonormal
    (I := I) (S.base.metric t) basis horth
  simpa [nablaRm04Field, SolutionOn.family, SolutionFamily.connection,
    SolutionFamily.rm04, metricNablaRic, metricCov, metricRm04, metricRicci,
    DifferentialGeometry.Geometry.Curvature.metricCov,
    DifferentialGeometry.Geometry.Curvature.metricRm04,
    DifferentialGeometry.Geometry.Curvature.metricRicci] using
    (DifferentialGeometry.Geometry.Connection.levi_civita_bianchi_trace_identities
      (I := I) (M := M) (S.base.metric t) basis
        (fun i j => if i = j then (1 : Real) else 0) hinv)

theorem HamiltonHarnack.hamilton_contracted_curvature_derivative_components_of_solution
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric t).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0) :
    contractedCurvatureDerivativeComponents
      (hamiltonNablaRmComponentOfSolution (I := I) S t x basis)
      (hamiltonNablaRicciComponentOfSolution (I := I) S t x basis) := by
  intro p q r
  have hcore := hamilton_bianchi_trace_components_of_solution
    (I := I) S t x basis horth
  have hDiv := curvature_divergence_eq_hamiltonP (I := I) basis
    (fun i j => if i = j then (1 : Real) else 0)
    (nablaRm04Field (I := I) S t x)
    (metricNablaRic (I := I) (M := M) (S.base.metric t) x)
    hcore.1 hcore.2.1 hcore.2.2 (basis r) (basis q) (basis p)
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, hamiltonP_apply] at hDiv
  rw [metricNablaRic_last_two_symm (I := I) (M := M) (S.base.metric t) x
    (basis q) (basis r) (basis p),
    metricNablaRic_last_two_symm (I := I) (M := M) (S.base.metric t) x
      (basis r) (basis q) (basis p)] at hDiv
  simpa [hamiltonNablaRmComponentOfSolution,
    hamiltonNablaRicciComponentOfSolution] using hDiv

theorem HamiltonHarnack.hamilton_differentiated_curvature_divergence_components_of_solution
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric t).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0) :
    differentiatedCurvatureDivergenceComponents
      (hamiltonNabla2RmComponentOfSolution (I := I) S t x basis)
      (hamiltonNablaPComponentOfSolution (I := I) S t x basis) := by
  intro d a e b
  let fixedNabla2Rm :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 5 x :=
    DifferentialGeometry.Tensor0SBundle.tensor0SCurry
      (I := I) (M := M) 5 x (nablaKRm04Field (I := I) S t 2 x) (basis d)
  let fixedNabla2Ric :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x :=
    DifferentialGeometry.Tensor0SBundle.tensor0SCurry
      (I := I) (M := M) 3 x
        (metricNabla2Ric (I := I) (M := M) (S.base.metric t) x) (basis d)
  have hSecond : SecondBianchiAt (I := I) fixedNabla2Rm := by
    intro A X Y Z W
    have h := DifferentialGeometry.Geometry.Connection.canRmSecond_nabla
      (I := I) (M := M) (S.base.metric t) (basis d) A X Y Z W
    simpa [fixedNabla2Rm, Tensor0SBundle.tensor0S_curry_apply_cons,
      nablaKRm04Field, SolutionOn.family, SolutionFamily.connection,
      SolutionFamily.rm04, metricCov, metricRm04,
      DifferentialGeometry.Geometry.Curvature.metricCov,
      DifferentialGeometry.Geometry.Curvature.metricRm04] using h
  have hRmSymm : NablaRmSymmAt (I := I) fixedNabla2Rm := by
    have h :=
      DifferentialGeometry.Geometry.Connection.levi_civita_second_covariant_riemann_symmetries
        (I := I) (M := M) (S.base.metric t) (x := x)
    refine ⟨?_, ?_, ?_⟩
    · intro A X Y Z W
      simpa [fixedNabla2Rm,
        Tensor0SBundle.tensor0S_curry_apply_cons,
        nablaKRm04Field, SolutionOn.family, SolutionFamily.connection,
        SolutionFamily.rm04, metricCov, metricRm04,
        DifferentialGeometry.Geometry.Curvature.metricCov,
        DifferentialGeometry.Geometry.Curvature.metricRm04] using
        h.1 (basis d) A X Y Z W
    · intro A X Y Z W
      simpa [fixedNabla2Rm,
        Tensor0SBundle.tensor0S_curry_apply_cons,
        nablaKRm04Field, SolutionOn.family, SolutionFamily.connection,
        SolutionFamily.rm04, metricCov, metricRm04,
        DifferentialGeometry.Geometry.Curvature.metricCov,
        DifferentialGeometry.Geometry.Curvature.metricRm04] using
        h.2.1 (basis d) A X Y Z W
    · intro A X Y Z W
      simpa [fixedNabla2Rm,
        Tensor0SBundle.tensor0S_curry_apply_cons,
        nablaKRm04Field, SolutionOn.family, SolutionFamily.connection,
        SolutionFamily.rm04, metricCov, metricRm04,
        DifferentialGeometry.Geometry.Curvature.metricCov,
        DifferentialGeometry.Geometry.Curvature.metricRm04] using
        h.2.2 (basis d) A X Y Z W
  have hinv := metricInverseInBasis_of_orthonormal
    (I := I) (S.base.metric t) basis horth
  have hRicTrace : NablaRicTraceAt (I := I) basis
      (fun i j => if i = j then (1 : Real) else 0)
      fixedNabla2Rm fixedNabla2Ric := by
    intro A B C
    have h :=
      DifferentialGeometry.Geometry.Connection.levi_civita_second_covariant_ricci_eq_riemann_trace
        (I := I) (M := M) (S.base.metric t) basis
        (fun i j => if i = j then (1 : Real) else 0) hinv
        (basis d) A B C
    simpa [fixedNabla2Rm, fixedNabla2Ric,
      Tensor0SBundle.tensor0S_curry_apply_cons,
      DifferentialGeometry.Tensor.RSTensor.metricTrace_finCons_vec3_eq_vec4,
      nablaKRm04Field, SolutionOn.family, SolutionFamily.connection,
      SolutionFamily.rm04, metricNabla2Ric, metricNablaRic, metricRicci,
      metricCov, metricRm04,
      DifferentialGeometry.Geometry.Curvature.metricCov,
      DifferentialGeometry.Geometry.Curvature.metricRm04] using h
  have hDiv := curvature_divergence_eq_hamiltonP (I := I) basis
    (fun i j => if i = j then (1 : Real) else 0)
    fixedNabla2Rm fixedNabla2Ric hSecond hRmSymm hRicTrace
    (basis e) (basis b) (basis a)
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true] at hDiv
  simpa [hamiltonNabla2RmComponentOfSolution,
    hamiltonNablaPComponentOfSolution, fixedNabla2Rm, fixedNabla2Ric,
    Tensor0SBundle.tensor0S_curry_apply_cons,
    DifferentialGeometry.Tensor.RSTensor.metricTrace_finCons_vec3_eq_vec4,
    hamiltonNablaPField_apply] using hDiv

theorem HamiltonHarnack.hamilton_rm_components_symm_of_solution
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) (basis : Module.Basis (Fin n) Real (TangentSpace I x)) :
    Rm04Symm (hamiltonRmComponentOfSolution (I := I) S (t : Real) x basis) := by
  have hRm13 := fun tau :
      DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D =>
    rm13OfSolution (I := I) S (tau : Real)
  have hLower := fun
      (tau : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D) (y : M) =>
    solution_rm04LowersRm13At (I := I) S (tau : Real) y
  have hInput := rm04InputSkew_regular
    (I := I) S S.base.rm13 S.base.rm04 hRm13 hLower t x
  have hOutput := rm04OutputSkew_regular
    (I := I) S S.base.rm13 S.base.rm04 hRm13 hLower t x
  have hPair := rm04PairSymm_regular
    (I := I) S S.base.rm13 S.base.rm04 hRm13 hLower t x
  have hFirst := rm04FirstBianchi_regular
    (I := I) S S.base.rm13 S.base.rm04 hRm13 hLower t x
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j k l
    simpa [hamiltonRmComponentOfSolution] using
      hInput (basis j) (basis i) (basis k) (basis l)
  · intro i j k l
    simpa [hamiltonRmComponentOfSolution] using
      hOutput (basis i) (basis j) (basis k) (basis l)
  · intro i j k l
    simpa [hamiltonRmComponentOfSolution] using
      hPair (basis i) (basis j) (basis k) (basis l)
  · intro i j k l
    simpa [hamiltonRmComponentOfSolution] using
      hFirst (basis i) (basis j) (basis k) (basis l)

theorem HamiltonHarnack.hamilton_nabla_rm_components_pair_symm_of_solution
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric t).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0) :
    forall e,
      Rm04PairSymm
        (hamiltonNablaRmComponentOfSolution (I := I) S t x basis e) := by
  have hSymm := (hamilton_bianchi_trace_components_of_solution
    (I := I) S t x basis horth).2.1
  intro e
  refine ⟨?_, ?_, ?_⟩
  · intro a b c d
    simpa [hamiltonNablaRmComponentOfSolution] using
      hSymm.2.1 (basis e) (basis b) (basis a) (basis c) (basis d)
  · intro a b c d
    simpa [hamiltonNablaRmComponentOfSolution] using
      hSymm.1 (basis e) (basis a) (basis b) (basis c) (basis d)
  · intro a b c d
    simpa [hamiltonNablaRmComponentOfSolution] using
      hSymm.2.2 (basis e) (basis a) (basis b) (basis c) (basis d)

theorem HamiltonHarnack.hamilton_curvature_ricci_trace_components_of_solution
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M) (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric (t : Real)).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0) :
    curvatureRicciTraceComponents
      (hamiltonRmComponentOfSolution (I := I) S (t : Real) x basis)
      (hamiltonRicciComponentOfSolution (I := I) S (t : Real) x basis) := by
  intro i j
  symm
  simpa [hamiltonRmComponentOfSolution, hamiltonRicciComponentOfSolution,
    SolutionOn.ricci, SolutionFamily.ricci] using
    (ricci_diag_eq_sum_rm04_diag_of_orthonormal
      (I := I) (S.base.metric (t : Real)) basis
      (S.ricci (t : Real)) (S.base.rm13 (t : Real)) (S.base.rm04 (t : Real))
      (ricciTraceOfSolution (I := I) S (t : Real))
      (solution_rm04LowersRm13At (I := I) S (t : Real) x) horth i j)

end DifferentialGeometry.PDE.RicciFlow
