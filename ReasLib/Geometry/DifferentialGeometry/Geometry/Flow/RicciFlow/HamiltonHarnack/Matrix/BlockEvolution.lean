/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Matrix.Quadratic
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Matrix.TestFields
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Matrix.Quadratic

/-! # Exact evolution of the matrix quadratic form -/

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

omit [SigmaCompactSpace M] in
theorem hamilton_harnack_block_exact_evolution_of_tensor_test_jet
    [I.Boundaryless]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (clock : HarnackClock) (ht : clock.time ∈ D.regular)
    (x : M) {n : Nat}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      (S.base.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (U_tensor : Real →
      Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
    (W : Real →
      Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1)
    (hUskew : ∀ X Y : TangentSpace I x,
      U_tensor clock.time x ![X, Y] = -U_tensor clock.time x ![Y, X])
    (hDW : totalNabla0SFun (I := I) (M := M) 1
      (metricCov (I := I) (M := M) (S.base.metric clock.time))
      (W clock.time) x = 0)
    (hDU : ∀ X Y Z : TangentSpace I x,
      totalNabla0SFun (I := I) (M := M) 2
          (metricCov (I := I) (M := M) (S.base.metric clock.time))
          (U_tensor clock.time) x ![X, Y, Z] =
        (1 / 2 : Real) *
            (metricRicci (I := I) (M := M) (S.base.metric clock.time) x
                ![X, Y] * W clock.time x (fun _ : Fin 1 => Z) -
              metricRicci (I := I) (M := M) (S.base.metric clock.time) x
                ![X, Z] * W clock.time x (fun _ : Fin 1 => Y)) +
          (1 / (4 * clock.elapsed) : Real) *
            ((S.base.metric clock.time).inner x X Y *
                W clock.time x (fun _ : Fin 1 => Z) -
              (S.base.metric clock.time).inner x X Z *
                W clock.time x (fun _ : Fin 1 => Y)))
    (hUtime : ∀ v : Fin 2 → TangentSpace I x,
      HasDerivAt (fun r : Real => U_tensor r x v)
        ((Geometry.Operator.roughLap0STensor (I := I)
            (S.base.metric clock.time)
            ((CanonicalSpatialDerivs0S.ofSmoothConnection
              (I := I)
              (metricCov (I := I) (M := M) (S.base.metric clock.time))
              (metricCov_smooth (I := I) (M := M) (S.base.metric clock.time))
              (U_tensor clock.time)).nabla2A x) -
          covariantEndomorphismAction0S (I := I) (U_tensor clock.time x)
            (ricciEndAt (I := I) (S.base.metric clock.time)
              (metricRicci (I := I) (M := M)
                (S.base.metric clock.time) x)).toContinuousLinearMap) v)
        clock.time)
    (hWtime : ∀ v : Fin 1 → TangentSpace I x,
      HasDerivAt (fun r : Real => W r x v)
        ((Geometry.Operator.roughLap0STensor (I := I)
              (S.base.metric clock.time)
              ((CanonicalSpatialDerivs0S.ofSmoothConnection
                (I := I)
                (metricCov (I := I) (M := M) (S.base.metric clock.time))
                (metricCov_smooth (I := I) (M := M) (S.base.metric clock.time))
                (W clock.time)).nabla2A x) +
            (1 / clock.elapsed : Real) • W clock.time x -
          covariantEndomorphismAction0S (I := I) (W clock.time x)
            (ricciEndAt (I := I) (S.base.metric clock.time)
              (metricRicci (I := I) (M := M)
                (S.base.metric clock.time) x)).toContinuousLinearMap) v)
        clock.time) :
    let q := testQuadratic S clock U_tensor W
    HasDerivAt (fun r : Real => q r x)
        (deriv (fun r : Real => q r x) clock.time) clock.time ∧
      deriv (fun r : Real => q r x) clock.time -
          laplacianAt (I := I) (flowG (I := I) S) clock.time
            (q clock.time) x =
        blockReaction S clock basis
          (fun i j => U_tensor clock.time x (vec2 (basis i) (basis j)))
          (fun i => W clock.time x (fun _ : Fin 1 => basis i)) := by
  classical
  dsimp only
  obtain ⟨dK, hKtimeRaw, hKheat⟩ :=
    hamiltonK_test_tensor_scalar_evolution
      (I := I) S hS clock ht x basis horth U_tensor hUtime
  have hKtime := hKtimeRaw.congr_deriv hKtimeRaw.deriv.symm
  rw [← hKtimeRaw.deriv] at hKheat
  obtain ⟨dP, hPtimeRaw, hPheat⟩ :=
    hamiltonP_test_tensor_scalar_evolution
      (I := I) S hS clock ht x basis horth U_tensor W hUtime hWtime
  have hPtime := hPtimeRaw.congr_deriv hPtimeRaw.deriv.symm
  rw [← hPtimeRaw.deriv] at hPheat
  obtain ⟨dM, hMtimeRaw, hMheat⟩ :=
    hamiltonM_test_tensor_scalar_evolution
      (I := I) S hS clock ht x basis horth W hWtime
  have hMtime := hMtimeRaw.congr_deriv hMtimeRaw.deriv.symm
  rw [← hMtimeRaw.deriv] at hMheat
  have hKSmooth : ContMDiff I 𝓘(Real, Real) ∞
      (hamiltonKTestScalar (I := I) S U_tensor clock.time) := by
    change ContMDiff I 𝓘(Real, Real) ∞ (fun y : M =>
      inner0S (I := I) (S.base.metric clock.time) y 4
        (hamiltonKField (I := I) S clock.time y)
        ((U_tensor clock.time y).product (U_tensor clock.time y)))
    simpa only [Nat.reduceAdd] using
      (inner0S_product_contMDiff (I := I) (S.base.metric clock.time)
        (hamiltonKField (I := I) S clock.time)
        (U_tensor clock.time) (U_tensor clock.time))
  have hPSmooth : ContMDiff I 𝓘(Real, Real) ∞
      (hamiltonPTestScalar (I := I) S U_tensor W clock.time) := by
    change ContMDiff I 𝓘(Real, Real) ∞ (fun y : M =>
      inner0S (I := I) (S.base.metric clock.time) y 3
        (hamiltonPField (I := I) (S.base.metric clock.time) y)
        ((U_tensor clock.time y).product (W clock.time y)))
    simpa only [Nat.reduceAdd] using
      (inner0S_product_contMDiff (I := I) (S.base.metric clock.time)
        (hamiltonPField (I := I) (S.base.metric clock.time))
        (U_tensor clock.time) (W clock.time))
  have hMSmooth : ContMDiff I 𝓘(Real, Real) ∞
      (hamiltonMTestScalar (I := I) S clock W clock.time) := by
    change ContMDiff I 𝓘(Real, Real) ∞ (fun y : M =>
      inner0S (I := I) (S.base.metric clock.time) y 2
        (hamiltonMOriginField (I := I) clock.origin clock.time
          (S.base.metric clock.time) y)
        ((W clock.time y).product (W clock.time y)))
    simpa only [Nat.reduceAdd] using
      (inner0S_product_contMDiff (I := I) (S.base.metric clock.time)
        (hamiltonMOriginField (I := I) clock.origin clock.time
          (S.base.metric clock.time))
        (W clock.time) (W clock.time))
  have hrows := hamiltonBlock_scalar_row_sum
    (I := I) (G := flowG (I := I) S) (t := clock.time) (x := x)
    (hamiltonKTestScalar (I := I) S U_tensor)
    (hamiltonPTestScalar (I := I) S U_tensor W)
    (hamiltonMTestScalar (I := I) S clock W)
    (hamiltonKTestScalarHeatAt (I := I) S clock x basis U_tensor)
    (hamiltonPTestScalarHeatAt (I := I) S clock x basis U_tensor W)
    (hamiltonMTestScalarHeatAt (I := I) S clock x basis W)
    hKtime hPtime hMtime hKSmooth hPSmooth hMSmooth hKheat hPheat hMheat
  constructor
  · change HasDerivAt (fun r : Real =>
      hamiltonKTestScalar (I := I) S U_tensor r x +
        2 * hamiltonPTestScalar (I := I) S U_tensor W r x +
        hamiltonMTestScalar (I := I) S clock W r x)
      (deriv (fun r : Real =>
        hamiltonKTestScalar (I := I) S U_tensor r x +
          2 * hamiltonPTestScalar (I := I) S U_tensor W r x +
          hamiltonMTestScalar (I := I) S clock W r x) clock.time) clock.time
    exact hrows.1
  · change deriv (fun r : Real =>
        hamiltonKTestScalar (I := I) S U_tensor r x +
          2 * hamiltonPTestScalar (I := I) S U_tensor W r x +
          hamiltonMTestScalar (I := I) S clock W r x) clock.time -
        laplacianAt (I := I) (flowG (I := I) S) clock.time
          (fun y =>
            hamiltonKTestScalar (I := I) S U_tensor clock.time y +
              2 * hamiltonPTestScalar (I := I) S U_tensor W clock.time y +
              hamiltonMTestScalar (I := I) S clock W clock.time y) x = _
    calc
      _ = hamiltonKTestScalarHeatAt (I := I) S clock x basis U_tensor +
          2 * hamiltonPTestScalarHeatAt
            (I := I) S clock x basis U_tensor W +
          hamiltonMTestScalarHeatAt (I := I) S clock x basis W := hrows.2
      _ = hamiltonBlockRawProduct
          (fun a b c d => hamiltonKField (I := I) S clock.time x
            (vec4 (I := I) (basis a) (basis b) (basis c) (basis d)))
          (fun a b c => hamiltonPField (I := I)
            (S.base.metric clock.time) x
              (vec3 (I := I) (basis a) (basis b) (basis c)))
          (fun a b => hamiltonMOriginField (I := I) clock.origin clock.time
            (S.base.metric clock.time) x
              (vec2 (I := I) (basis a) (basis b)))
          (fun a b c d => hamiltonKFixedHeatAt (I := I) S clock x basis
            (vec4 (I := I) (basis a) (basis b) (basis c) (basis d)))
          (fun a b c => hamiltonPFixedHeatAt (I := I) S clock x basis
            (vec3 (I := I) (basis a) (basis b) (basis c)))
          (fun a b => hamiltonMFixedHeatAt (I := I) S clock x basis
            (vec2 (I := I) (basis a) (basis b)))
          (fun e a b c d => hamiltonKNablaField (I := I) S clock.time x
            (vec5 (I := I) (basis e) (basis a) (basis b) (basis c) (basis d)))
          (fun e a b c => hamiltonNablaPField (S.base.metric clock.time) x
            (vec4 (I := I) (basis e) (basis a) (basis b) (basis c)))
          (fun e a b => metricNabla0S (S.base.metric clock.time) (U_tensor clock.time) x
              (vec3 (I := I) (basis e) (basis a) (basis b)))
          (fun a => ((1 / clock.elapsed : Real) • W clock.time x)
            (fun _ : Fin 1 => basis a))
          (fun a b => U_tensor clock.time x
            (vec2 (I := I) (basis a) (basis b)))
          (fun a => W clock.time x (fun _ : Fin 1 => basis a)) := by
        have hWNabla :
            metricNabla0S (S.base.metric clock.time) (W clock.time) x = 0 := by
          exact hDW
        have hWcurry (e : Fin n) :
            tensor0SCurry (I := I) (M := M) 1 x
                (metricNabla0S (S.base.metric clock.time) (W clock.time) x) (basis e) = 0 := by
          rw [hWNabla]
          ext v
          simp
        have hzeroProductLeft {p q : Nat}
            (A : Tensor0SSpace q I x) :
            (0 : Tensor0SSpace p I x).product A = 0 := by
          ext v
          simp [Tensor0SSpace.product_apply]
        have hzeroProductRight {p q : Nat}
            (A : Tensor0SSpace p I x) :
            A.product (0 : Tensor0SSpace q I x) = 0 := by
          ext v
          simp [Tensor0SSpace.product_apply]
        have hinnerZero {s : Nat} (A : Tensor0SSpace s I x) :
            inner0S (I := I) (S.base.metric clock.time) x s A 0 = 0 := by
          simp [inner0S, MetricFiberData.inner]
        have hinv := metricInverseInBasis_of_orthonormal
          (I := I) (S.base.metric clock.time) basis horth
        have hMcomm := inner0S_product_comm_one_of_finAddFlip
          (I := I) (S.base.metric clock.time) basis hinv
          (hamiltonMOriginField (I := I) clock.origin clock.time
            (S.base.metric clock.time) x)
          ((1 / clock.elapsed : Real) • W clock.time x) (W clock.time x)
          (hamiltonMOriginField_finAddFlip
            (I := I) S hS clock ht x)
        rw [hamiltonBlockRawProduct_eq_inner0S
          (I := I) (S.base.metric clock.time) basis horth]
        unfold hamiltonKTestScalarHeatAt hamiltonPTestScalarHeatAt
          hamiltonMTestScalarHeatAt inner0SSquareFixedHeatAt
          inner0SProductFixedHeatAt
        simp only [flowG, Nat.reduceAdd]
        simp only [hWcurry, hzeroProductLeft, hzeroProductRight,
          add_zero, hinnerZero, Finset.sum_const_zero,
          mul_zero, sub_zero]
        rw [← hMcomm]
        ring
      _ = hamiltonBlockJ
            (fun a b c d => S.base.rm04 clock.time x
              (vec4 (I := I) (basis a) (basis b) (basis d) (basis c)))
            (fun a b c => hamiltonPField (I := I)
              (S.base.metric clock.time) x
                (vec3 (I := I) (basis a) (basis b) (basis c)))
            (fun a b => hamiltonMOriginField (I := I) clock.origin clock.time
              (S.base.metric clock.time) x
                (vec2 (I := I) (basis a) (basis b)))
            (fun a b => U_tensor clock.time x
              (vec2 (I := I) (basis a) (basis b)))
            (fun a => W clock.time x (fun _ : Fin 1 => basis a)) +
          hamiltonBlockSigmaSquare
            (fun a b c d => S.base.rm04 clock.time x
              (vec4 (I := I) (basis a) (basis b) (basis d) (basis c)))
            (fun a b c => hamiltonPField (I := I)
              (S.base.metric clock.time) x
                (vec3 (I := I) (basis a) (basis b) (basis c)))
            (fun a b => U_tensor clock.time x
              (vec2 (I := I) (basis a) (basis b)))
            (fun a => W clock.time x (fun _ : Fin 1 => basis a)) := by
        let R : Fin n → Fin n → Fin n → Fin n → Real := fun a b c d =>
          S.base.rm04 clock.time x
            (vec4 (I := I) (basis a) (basis b) (basis c) (basis d))
        let Ric : Fin n → Fin n → Real := fun a b =>
          metricRicci (I := I) (M := M) (S.base.metric clock.time) x
            (vec2 (I := I) (basis a) (basis b))
        let nablaR : Fin n → Fin n → Fin n → Fin n → Fin n → Real :=
          fun e a b c d => nablaRm04Field (I := I) S clock.time x
            (vec5 (I := I) (basis e) (basis a) (basis b) (basis c) (basis d))
        let nablaRic : Fin n → Fin n → Fin n → Real := fun a b c =>
          metricNablaRic (I := I) (M := M) (S.base.metric clock.time) x
            (vec3 (I := I) (basis a) (basis b) (basis c))
        let nablaP : Fin n → Fin n → Fin n → Fin n → Real := fun e a b c =>
          hamiltonNablaPField (I := I) (S.base.metric clock.time) x
            (vec4 (I := I) (basis e) (basis a) (basis b) (basis c))
        let nablaM : Fin n → Fin n → Fin n → Real := fun e a b =>
          metricNabla0S (S.base.metric clock.time) (hamiltonMOriginField clock.origin clock.time (S.base.metric clock.time)) x
            (vec3 (I := I) (basis e) (basis a) (basis b))
        let Uc : Fin n → Fin n → Real := fun a b =>
          U_tensor clock.time x (vec2 (I := I) (basis a) (basis b))
        let Wc : Fin n → Real := fun a =>
          W clock.time x (fun _ : Fin 1 => basis a)
        have hRm : Rm04Symm R := by
          exact (hamilton_rm_components_symm_of_solution
              (I := I) S ⟨clock.time, ht⟩ x basis)
        have hNablaRm : ∀ e, Rm04PairSymm (nablaR e) := by
          exact (hamilton_nabla_rm_components_pair_symm_of_solution
              (I := I) S clock.time x basis horth)
        have hRic : ∀ a b, Ric a b = Ric b a := by
          intro a b
          exact metricRicciAt_symm (I := I) (S.base.metric clock.time) x
            (basis a) (basis b)
        have hNablaRic : ∀ a b c, nablaRic a b c = nablaRic a c b := by
          intro a b c
          exact metricNablaRic_last_two_symm
            (I := I) (M := M) (S.base.metric clock.time) x
              (basis a) (basis b) (basis c)
        have hTrace : curvatureRicciTraceComponents R Ric := by
          exact (hamilton_curvature_ricci_trace_components_of_solution
              (I := I) S ⟨clock.time, ht⟩ x basis horth)
        have hContract :
            contractedCurvatureDerivativeComponents nablaR nablaRic := by
          exact (hamilton_contracted_curvature_derivative_components_of_solution
              (I := I) S clock.time x basis horth)
        have hNablaPSkew : ∀ e a b c,
            nablaP e a b c = -nablaP e b a c := by
          intro e a b c
          simp only [nablaP, hamiltonNablaPField_apply]
          ring
        have hinv := metricInverseInBasis_of_orthonormal
          (I := I) (S.base.metric clock.time) basis horth
        have hdiv (a b : Fin n) :
            hamiltonDivPAt (I := I) (S.base.metric clock.time) x
                (vec2 (I := I) (basis a) (basis b)) =
              ∑ e, nablaP e e a b := by
          have h := hamiltonDivPAt_apply_eq_trace_hamiltonNablaP
            (I := I) (S.base.metric clock.time) basis
              (identityInvMetric (Idx := Fin n)) hinv (basis a) (basis b)
          simp only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul,
            zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
          simpa only [nablaP] using h
        have hdivfun :
            (fun a b => ∑ e, nablaP e e a b) =
              fun a b => hamiltonDivPAt (I := I)
                (S.base.metric clock.time) x
                  (vec2 (I := I) (basis a) (basis b)) := by
          funext a b
          exact (hdiv a b).symm
        have hMfield :
            hamiltonMOriginField (I := I) clock.origin clock.time
                (S.base.metric clock.time) x =
              hamiltonMAt (I := I) clock (S.base.metric clock.time) x := by
          exact (hamiltonMOriginField_eq_hamiltonMAt (I := I) S hS clock ht x)
        have hMcomponent (a b : Fin n) :
            hamiltonMComponent clock R Ric
                (fun i j => ∑ e, nablaP e e i j) a b =
              hamiltonMOriginField (I := I) clock.origin clock.time
                (S.base.metric clock.time) x
                  (vec2 (I := I) (basis a) (basis b)) := by
          rw [hdivfun]
          have hRmetric : R = fun i j k l =>
              metricRm04 (I := I) (M := M) (S.family.metric clock.time) x
                (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)) := by
            rfl
          have hRicmetric : Ric = fun i j =>
              metricRicci (I := I) (M := M) (S.family.metric clock.time) x
                (vec2 (I := I) (basis i) (basis j)) := by
            rfl
          have hDivmetric :
              (fun i j => hamiltonDivPAt (I := I)
                (S.base.metric clock.time) x
                  (vec2 (I := I) (basis i) (basis j))) =
                fun i j => hamiltonDivPAt (I := I)
                  (S.family.metric clock.time) x
                    (vec2 (I := I) (basis i) (basis j)) := by
            rfl
          have hcanon := hamiltonMComponent_eq_hamiltonMAt_orthonormal
            (I := I) S hS clock ht x basis horth a b
          have happ := congrArg (fun T : Tensor0SSpace 2 I x =>
            T (vec2 (I := I) (basis a) (basis b))) hMfield
          rw [hRmetric, hRicmetric, hDivmetric]
          exact hcanon.trans happ.symm
        have hM : ∀ a b,
            hamiltonMComponent clock R Ric
                (fun i j => ∑ e, nablaP e e i j) a b =
              hamiltonMComponent clock R Ric
                (fun i j => ∑ e, nablaP e e i j) b a := by
          intro a b
          rw [hMcomponent, hMcomponent]
          have hab := congrArg (fun T : Tensor0SSpace 2 I x =>
            T (vec2 (I := I) (basis a) (basis b))) hMfield
          have hba := congrArg (fun T : Tensor0SSpace 2 I x =>
            T (vec2 (I := I) (basis b) (basis a))) hMfield
          exact hab.trans ((hamiltonMAt_symm
            (I := I) S clock ht x (basis a) (basis b)).trans hba.symm)
        have hU : ∀ a b, Uc a b = -Uc b a := by
          intro a b
          change U_tensor clock.time x
              (vec2 (I := I) (basis a) (basis b)) =
            -U_tensor clock.time x
              (vec2 (I := I) (basis b) (basis a))
          have hv (X Y : TangentSpace I x) :
              vec2 (I := I) X Y = ![X, Y] := by
            funext i
            fin_cases i <;> rfl
          simpa only [hv] using hUskew (basis a) (basis b)
        have hKcomp (a b c d : Fin n) :
            hamiltonKField (I := I) S clock.time x
                (vec4 (I := I) (basis a) (basis b) (basis c) (basis d)) =
              R a b d c := by
          simp only [hamiltonKField, R, Tensor0SField.domDomCongr_apply,
            Tensor0SSpace.domDomCongr_apply]
          congr 1
          funext i
          fin_cases i <;> rfl
        have hPcomp (a b c : Fin n) :
            hamiltonPField (I := I) (S.base.metric clock.time) x
                (vec3 (I := I) (basis a) (basis b) (basis c)) =
              hamiltonPComponent nablaRic a b c := by
          simp only [hamiltonPField_apply, hamiltonPAt_apply,
            hamiltonPComponent, nablaRic]
        have hLKcomp (a b c d : Fin n) :
            hamiltonKFixedHeatAt (I := I) S clock x basis
                (vec4 (I := I) (basis a) (basis b) (basis c) (basis d)) =
              hamiltonRmReactionComponent R a b d c := by
          simpa only [hamiltonKFixedHeatAt, hamiltonKTimeDerivativeAt,
            hamiltonKNabla2Field, hamiltonTestRicciEndAt,
            hamiltonTestRicciAt, R] using
            (hamiltonK_fixedHeat_component
              (I := I) S ⟨clock.time, ht⟩ x basis horth hRm hTrace a b c d)
        have hLPcomp (a b c : Fin n) :
            hamiltonPFixedHeatAt (I := I) S clock x basis
                (vec3 (I := I) (basis a) (basis b) (basis c)) =
              hamiltonPEvolutionReactionComponent
                R Ric nablaR nablaRic a b c := by
          simpa only [R, Ric, nablaR, nablaRic] using
            (hamiltonPFixedHeatAt_component
              (I := I) S hS clock ht x basis horth a b c)
        have hLMcomp (a b : Fin n) :
            hamiltonMFixedHeatAt (I := I) S clock x basis
                (vec2 (I := I) (basis a) (basis b)) =
              hamiltonMEvolutionReactionComponent clock R Ric nablaRic nablaP
                (fun i j => ∑ e, nablaP e e i j) a b := by
          rw [hdivfun]
          simpa only [R, Ric, nablaRic, nablaP] using
            (hamiltonMFixedHeatAt_component
              (I := I) S hS clock ht x basis horth a b)
        have hDKcomp (e a b c d : Fin n) :
            hamiltonKNablaField (I := I) S clock.time x
                (vec5 (I := I) (basis e) (basis a) (basis b) (basis c) (basis d)) =
              nablaR e a b d c := by
          simp only [hamiltonKNablaField, nablaR,
            Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
          congr 1
          funext i
          fin_cases i <;> rfl
        have hDPcomp (e a b c : Fin n) :
            hamiltonNablaPField (S.base.metric clock.time) x
                (vec4 (I := I) (basis e) (basis a) (basis b) (basis c)) =
              nablaP e a b c := by
          rfl
        have hDUcomp (e a b : Fin n) :
            metricNabla0S (S.base.metric clock.time) (U_tensor clock.time) x
                (vec3 (I := I) (basis e) (basis a) (basis b)) =
              hamiltonTestJetDU clock Ric
                (fun i j => if i = j then (1 : Real) else 0) Wc e a b := by
          change totalNabla0SFun (I := I) (M := M) 2
              (metricCov (I := I) (M := M) (S.base.metric clock.time))
              (U_tensor clock.time) x
                (vec3 (I := I) (basis e) (basis a) (basis b)) = _
          have hslots : vec3 (I := I) (basis e) (basis a) (basis b) =
              ![basis e, basis a, basis b] := by
            funext i
            fin_cases i <;> rfl
          rw [hslots]
          rw [hDU]
          simp only [hamiltonTestJetDU, Ric, Wc, horth]
          have hslotsEA : vec2 (I := I) (basis e) (basis a) =
              ![basis e, basis a] := by
            funext i
            fin_cases i <;> rfl
          have hslotsEB : vec2 (I := I) (basis e) (basis b) =
              ![basis e, basis b] := by
            funext i
            fin_cases i <;> rfl
          rw [← hslotsEA, ← hslotsEB]
        have hLWcomp (a : Fin n) :
            ((1 / clock.elapsed : Real) • W clock.time x)
                (fun _ : Fin 1 => basis a) =
              (1 / clock.elapsed) * Wc a := by
          simp only [Tensor0SSpace.smul_apply, smul_eq_mul, Wc]
        have hraw :
            hamiltonBlockRawProduct
                (fun a b c d => hamiltonKField (I := I) S clock.time x
                  (vec4 (I := I) (basis a) (basis b) (basis c) (basis d)))
                (fun a b c => hamiltonPField (I := I)
                  (S.base.metric clock.time) x
                    (vec3 (I := I) (basis a) (basis b) (basis c)))
                (fun a b => hamiltonMOriginField (I := I) clock.origin clock.time
                  (S.base.metric clock.time) x
                    (vec2 (I := I) (basis a) (basis b)))
                (fun a b c d => hamiltonKFixedHeatAt
                  (I := I) S clock x basis
                    (vec4 (I := I) (basis a) (basis b) (basis c) (basis d)))
                (fun a b c => hamiltonPFixedHeatAt (I := I) S clock x basis
                  (vec3 (I := I) (basis a) (basis b) (basis c)))
                (fun a b => hamiltonMFixedHeatAt (I := I) S clock x basis
                  (vec2 (I := I) (basis a) (basis b)))
                (fun e a b c d => hamiltonKNablaField
                  (I := I) S clock.time x
                    (vec5 (I := I) (basis e) (basis a) (basis b)
                      (basis c) (basis d)))
                (fun e a b c => hamiltonNablaPField (S.base.metric clock.time) x
                    (vec4 (I := I) (basis e) (basis a) (basis b) (basis c)))
                (fun e a b => metricNabla0S (S.base.metric clock.time) (U_tensor clock.time) x
                    (vec3 (I := I) (basis e) (basis a) (basis b)))
                (fun a => ((1 / clock.elapsed : Real) • W clock.time x)
                  (fun _ : Fin 1 => basis a)) Uc Wc =
              hamiltonBlockRawProduct
                (fun a b c d => R a b d c) (hamiltonPComponent nablaRic)
                (hamiltonMComponent clock R Ric
                  (fun i j => ∑ e, nablaP e e i j))
                (fun a b c d => hamiltonRmReactionComponent R a b d c)
                (hamiltonPEvolutionReactionComponent R Ric nablaR nablaRic)
                (hamiltonMEvolutionReactionComponent clock R Ric nablaRic nablaP
                  (fun i j => ∑ e, nablaP e e i j))
                (fun e a b c d => nablaR e a b d c) nablaP
                (hamiltonTestJetDU clock Ric
                  (fun i j => if i = j then (1 : Real) else 0) Wc)
                (fun a => (1 / clock.elapsed) * Wc a) Uc Wc := by
          unfold hamiltonBlockRawProduct
          simp_rw [hKcomp, hPcomp, ← hMcomponent, hLKcomp, hLPcomp,
            hLMcomp, hDKcomp, hDPcomp, hDUcomp, hLWcomp]
        rw [hraw]
        have hheatRaw := hamiltonBlock_heat_product_eq_raw
          (fun a b c d => R a b d c) (hamiltonPComponent nablaRic)
          (hamiltonMComponent clock R Ric (fun i j => ∑ e, nablaP e e i j))
          (fun a b c d => hamiltonRmReactionComponent R a b d c)
          (hamiltonPEvolutionReactionComponent R Ric nablaR nablaRic)
          (hamiltonMEvolutionReactionComponent clock R Ric nablaRic nablaP
            (fun i j => ∑ e, nablaP e e i j))
          (fun e a b c d => nablaR e a b d c) nablaP nablaM
          (hamiltonTestJetDU clock Ric
            (fun i j => if i = j then (1 : Real) else 0) Wc)
          (fun _ => 0) (fun _ _ => 0)
          (fun a => (1 / clock.elapsed) * Wc a) Uc Wc
          (by simp) (by simp) hM
        rw [← hheatRaw]
        have hblock := hamiltonBlock_heat_product_eq_j_add_sigma_square
          clock R Ric nablaR nablaRic nablaP nablaM Uc Wc hRm hNablaRm
          hRic hNablaRic hTrace hContract hNablaPSkew hM hU
        rw [hblock]
        have hPfun : hamiltonPComponent nablaRic = fun a b c =>
            hamiltonPField (I := I) (S.base.metric clock.time) x
              (vec3 (I := I) (basis a) (basis b) (basis c)) := by
          funext a b c
          exact (hPcomp a b c).symm
        have hMfun :
            hamiltonMComponent clock R Ric
                (fun i j => ∑ e, nablaP e e i j) =
              fun a b => hamiltonMOriginField (I := I)
                clock.origin clock.time (S.base.metric clock.time) x
                  (vec2 (I := I) (basis a) (basis b)) := by
          funext a b
          exact hMcomponent a b
        rw [hPfun, hMfun]

omit [SigmaCompactSpace M] in
theorem hamilton_harnack_block_exact_evolution
    [I.Boundaryless]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (clock : HarnackClock) (ht : clock.time ∈ D.regular)
    (x : M) {n : Nat}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      (S.base.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (U₀ : HamiltonHarnackTwoForm (TangentSpace I x))
    (W₀ : StrongDual Real (TangentSpace I x)) :
    ∃ (U_tensor : Real →
        Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
      (W : Real →
        Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1),
      U_tensor clock.time x = U₀.toTensor0S ∧
      (∀ Z : TangentSpace I x,
        W clock.time x (fun _ : Fin 1 => Z) = W₀ Z) ∧
      let q := testQuadratic S clock U_tensor W
      HasDerivAt (fun r : Real => q r x)
          (deriv (fun r : Real => q r x) clock.time) clock.time ∧
        deriv (fun r : Real => q r x) clock.time -
            laplacianAt (I := I) (flowG (I := I) S) clock.time
              (q clock.time) x =
          blockReaction S clock basis
            (fun i j => U₀ ![basis i, basis j])
            (fun i => W₀ (basis i)) := by
  classical
  have hmc : IsMetricCompatible (I := I)
      (metricCov (I := I) (M := M) (S.base.metric clock.time))
      (S.base.metric clock.time) := by
    simpa [metricCov] using
      leviCivitaConnectionOfMetric_isMetricCompatible
        (I := I) (S.base.metric clock.time)
  obtain ⟨U, U_tensor, W, hU_tensor, _, _, hUvalue, hWvalue,
      hDW, hDU, hUtime, hWtime⟩ :=
    hamilton_test_jet_realization
      (I := I)
      (metricCov (I := I) (M := M) (S.base.metric clock.time))
      (metricCov_smooth (I := I) (M := M) (S.base.metric clock.time))
      (S.base.metric clock.time) hmc x clock
      (metricRicci (I := I) (M := M) (S.base.metric clock.time) x) U₀ W₀
  have hDU' : ∀ X Y Z : TangentSpace I x,
      totalNabla0SFun (I := I) (M := M) 2
          (metricCov (I := I) (M := M) (S.base.metric clock.time))
          (U_tensor clock.time) x ![X, Y, Z] =
        (1 / 2 : Real) *
            (metricRicci (I := I) (M := M) (S.base.metric clock.time) x
                ![X, Y] * W clock.time x (fun _ : Fin 1 => Z) -
              metricRicci (I := I) (M := M) (S.base.metric clock.time) x
                ![X, Z] * W clock.time x (fun _ : Fin 1 => Y)) +
          (1 / (4 * clock.elapsed) : Real) *
            ((S.base.metric clock.time).inner x X Y *
                W clock.time x (fun _ : Fin 1 => Z) -
              (S.base.metric clock.time).inner x X Z *
                W clock.time x (fun _ : Fin 1 => Y)) := by
    intro X Y Z
    simpa only [hWvalue] using hDU X Y Z
  have hUskew (X Y : TangentSpace I x) :
      U_tensor clock.time x ![X, Y] =
        -U_tensor clock.time x ![Y, X] := by
    rw [← hU_tensor clock.time x]
    have hswap := (U clock.time x).map_swap (v := ![Y, X])
      (i := (0 : Fin 2)) (j := 1) (by decide)
    have hv : ![Y, X] ∘ Equiv.swap (0 : Fin 2) 1 = ![X, Y] := by
      funext q
      fin_cases q <;> simp
    rw [hv] at hswap
    exact hswap
  have hexact := hamilton_harnack_block_exact_evolution_of_tensor_test_jet
    (I := I) S hS clock ht x basis horth U_tensor W hUskew hDW hDU'
      hUtime hWtime
  have hUvalueTensor : U_tensor clock.time x = U₀.toTensor0S := by
    calc
      U_tensor clock.time x = (U clock.time x).toTensor0S :=
        (hU_tensor clock.time x).symm
      _ = U₀.toTensor0S := congrArg
        (HamiltonHarnackTwoForm.toTensor0S (I := I)) hUvalue
  have hUcomp (a b : Fin n) :
      U_tensor clock.time x (vec2 (I := I) (basis a) (basis b)) =
        U₀ ![basis a, basis b] := by
    rw [hUvalueTensor]
    simp only [HamiltonHarnackTwoForm.toTensor0S_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
  refine ⟨U_tensor, W, hUvalueTensor, hWvalue, ?_⟩
  simpa only [hUcomp, hWvalue] using hexact

end DifferentialGeometry.PDE.RicciFlow
