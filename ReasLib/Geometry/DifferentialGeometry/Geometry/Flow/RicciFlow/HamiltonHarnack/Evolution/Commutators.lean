/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.HeatCommutator
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.Evolution.ReactionBound
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Calculus.FrozenSlot

/-! # Differentiated tensor Ricci identities in an orthonormal frame -/

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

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

open DifferentialGeometry.Integral.DivergenceTheorem
  DifferentialGeometry.Integral.Measure in
private theorem freezeAllBut0SField_chartBasis_contMDiffOn
    {q : Nat}
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) q)
    (r : Fin q)
    (V : Fin q -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (a : M) (j : Fin (Module.finrank Real E)) :
    ContMDiffOn I 𝓘(Real) ∞
      (fun y : M =>
        freezeAllBut0SField (I := I) (M := M) A r V y
          (fun _ : Fin 1 => chartBasisVecFiber (I := I) a j y))
      (chartAt H a).source := by
  intro y hy
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hvec :
      ContMDiffAt I (I.prod 𝓘(Real, E)) ∞
        (fun z : M =>
          TotalSpace.mk' E (E := fun p : M => TangentSpace I p) z
            (chartBasisVecFiber (I := I) a j z)) y :=
    (chartBasisVec_contMDiffOn (I := I) a j).contMDiffAt
      ((trivializationAt E (TangentSpace I) a).open_baseSet.mem_nhds (by
        rw [trivializationAt_baseSet_eq_chartAt_source (I := I) (M := M)]
        exact hy))
  exact TensorMultilinear.contMDiffAt_section_apply
    (𝕜 := Real) (I := I) (M := M) (n := 1)
    (x₀ := y)
    (T := fun z : M => freezeAllBut0SField (I := I) (M := M) A r V z)
    ((freezeAllBut0SField (I := I) (M := M) A r V).contMDiff y)
    (v := fun _ : Fin 1 => fun z : M => chartBasisVecFiber (I := I) a j z)
    (fun _ => hvec)

open DifferentialGeometry.Integral.DivergenceTheorem in
private noncomputable def frozenSlotSharpSection
    {q : Nat}
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) q)
    (r : Fin q)
    (V : Fin q -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)) :
    ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
  ContMDiffSection.mk
    (fun y : M =>
      cotangentSharp (I := I) g y
        (freezeAllBut0SField (I := I) (M := M) A r V y))
    (cotangentSharp_gen_contMDiff_total (I := I) g
      (fun a j => freezeAllBut0SField_chartBasis_contMDiffOn
        (I := I) A r V a j))

@[simp] private theorem frozenSlotSharpSection_apply
    {q : Nat}
    (g : SmoothRiemannianMetric I M)
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) q)
    (r : Fin q)
    (V : Fin q -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)) (y : M) :
    frozenSlotSharpSection (I := I) g A r V y =
      cotangentSharp (I := I) g y
        (freezeAllBut0SField (I := I) (M := M) A r V y) :=
  rfl

private theorem curvatureActionSummand_mvfderiv
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {q : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M)
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) q)
    (r : Fin q)
    (X Y Z : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (V : Fin q -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (hY : (S.family.connection (t : Real) (fun y : M => Y y) x) (X x) = 0)
    (hZ : (S.family.connection (t : Real) (fun y : M => Z y) x) (X x) = 0)
    (hV : forall i,
      (S.family.connection (t : Real) (fun y : M => V i y) x) (X x) = 0) :
    mvfderiv (I := I)
        (fun y : M =>
          S.base.rm04 (t : Real) y
            (vec4 (I := I) (Y y) (Z y) (V r y)
              (frozenSlotSharpSection (I := I) (S.base.metric (t : Real)) A r V y)))
        x (X x) =
      nablaRm04Field (I := I) S (t : Real) x
          (vec5 (I := I) (X x) (Y x) (Z x) (V r x)
            (frozenSlotSharpSection (I := I) (S.base.metric (t : Real)) A r V x)) +
        S.base.rm04 (t : Real) x
          (vec4 (I := I) (Y x) (Z x) (V r x)
            (cotangentSharp (I := I) (S.base.metric (t : Real)) x
              (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x
                ((totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
                  1 (S.family.connection (t : Real))
                  (freezeAllBut0SField (I := I) (M := M) A r V)
                  (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
                    1 (S.family.connection (t : Real)) (by
                      simpa [SolutionFamily.connection, metricCov] using
                        metricCov_smooth (I := I) (M := M) (S.base.metric (t : Real)))
                    (freezeAllBut0SField (I := I) (M := M) A r V))) x) (X x)))) := by
  classical
  let cov := S.family.connection (t : Real)
  let B := freezeAllBut0SField (I := I) (M := M) A r V
  let DB := totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    1 cov B
    (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
      1 cov (by
        simpa [cov, SolutionFamily.connection, metricCov] using
          metricCov_smooth (I := I) (M := M) (S.base.metric (t : Real))) B)
  have hDB : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 1 cov B DB :=
    totalNabla0S_realizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      1 cov B _
  let W : Fin 4 -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) :=
    ![Y, Z, V r,
      frozenSlotSharpSection (I := I) (S.base.metric (t : Real)) A r V]
  have heval :=
    (nablaRm04Field_realizes (I := I) S (t : Real)).eval_smooth_slots X W x
  have hscalar :
      (fun y : M => S.base.rm04 (t : Real) y (fun i : Fin 4 => W i y)) =
        fun y : M =>
          S.base.rm04 (t : Real) y
            (vec4 (I := I) (Y y) (Z y) (V r y)
              (frozenSlotSharpSection (I := I)
                (S.base.metric (t : Real)) A r V y)) := by
    funext y
    congr 1
    funext i
    fin_cases i <;> rfl
  have hcons :
      Fin.cons (X x) (fun i : Fin 4 => W i x) =
        vec5 (I := I) (X x) (Y x) (Z x) (V r x)
          (frozenSlotSharpSection (I := I) (S.base.metric (t : Real)) A r V x) := by
    funext i
    fin_cases i <;> rfl
  have hsharp :
      (cov
          (fun y : M =>
            cotangentSharp (I := I) (S.base.metric (t : Real)) y (B y)) x)
          (X x) =
        cotangentSharp (I := I) (S.base.metric (t : Real)) x
          (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x (DB x) (X x)) := by
    exact cotangentSharp_cov_eq_sharp_curry_of_mdiffAt (I := I)
      cov (S.base.metric (t : Real))
      (solution_isMetricCompatible (I := I) S (t : Real)) B DB hDB X x
      (cotangentSharp_gen_mdiffAt (I := I) (S.base.metric (t : Real))
        (fun a j => freezeAllBut0SField_chartBasis_contMDiffOn
          (I := I) A r V a j) x)
  have hcorr :
      (∑ i : Fin 4,
          S.base.rm04 (t : Real) x
            (Function.update (fun j : Fin 4 => W j x) i
              ((cov (fun y : M => W i y) x) (X x)))) =
        S.base.rm04 (t : Real) x
          (vec4 (I := I) (Y x) (Z x) (V r x)
            (cotangentSharp (I := I) (S.base.metric (t : Real)) x
              (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x (DB x) (X x)))) := by
    rw [Fin.sum_univ_four]
    have h0 : (cov (fun y : M => W 0 y) x) (X x) = 0 := hY
    have h1 : (cov (fun y : M => W 1 y) x) (X x) = 0 := hZ
    have h2 : (cov (fun y : M => W 2 y) x) (X x) = 0 := hV r
    have h3 :
        (cov (fun y : M => W 3 y) x) (X x) =
          cotangentSharp (I := I) (S.base.metric (t : Real)) x
            (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x (DB x) (X x)) := by
      simpa [W, B, frozenSlotSharpSection_apply] using hsharp
    rw [h0, h1, h2, h3]
    rw [show S.base.rm04 (t : Real) x
        (Function.update (fun j : Fin 4 => W j x) 0 (0 : TangentSpace I x)) = 0 from
      (S.base.rm04 (t : Real) x).map_update_zero _ 0]
    rw [show S.base.rm04 (t : Real) x
        (Function.update (fun j : Fin 4 => W j x) 1 (0 : TangentSpace I x)) = 0 from
      (S.base.rm04 (t : Real) x).map_update_zero _ 1]
    rw [show S.base.rm04 (t : Real) x
        (Function.update (fun j : Fin 4 => W j x) 2 (0 : TangentSpace I x)) = 0 from
      (S.base.rm04 (t : Real) x).map_update_zero _ 2]
    simp only [zero_add, add_zero]
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [hscalar] at heval
  rw [hcons, hcorr] at heval
  simpa [cov, B, DB] using eq_add_of_sub_eq heval.symm

theorem differentiatedTensorRicciIdentityComponents_of_orthonormalBasis
    [CompleteSpace E] [T2Space M]
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    {n q : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (t : DifferentialGeometry.Geometry.Curvature.RealTimeInterval.RegularTime D)
    (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric (t : Real)).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) q)
    (DA : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (q + 1))
    (D2A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (q + 2))
    (D3A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (q + 3))
    (hDA : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) q (S.family.connection (t : Real)) A DA)
    (hD3A : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) (q + 2) (S.family.connection (t : Real)) D2A D3A)
    (hId : forall y,
      Tensor0SRicciIdentityAt (I := I) (S.base.rm13 (t : Real)) (A y) (D2A y))
    (hSkewLast : forall a b c d,
      S.base.rm04 (t : Real) x
          (vec4 (I := I) (basis a) (basis b) (basis c) (basis d)) =
        -S.base.rm04 (t : Real) x
          (vec4 (I := I) (basis a) (basis b) (basis d) (basis c)))
    (hNablaSkewLast : forall e a b c d,
      nablaRm04Field (I := I) S (t : Real) x
          (vec5 (I := I) (basis e) (basis a) (basis b) (basis c) (basis d)) =
        -nablaRm04Field (I := I) S (t : Real) x
          (vec5 (I := I) (basis e) (basis a) (basis b) (basis d) (basis c))) :
    differentiatedTensorRicciIdentityComponents
      (fun a b c d =>
        S.base.rm04 (t : Real) x
          (vec4 (I := I) (basis a) (basis b) (basis c) (basis d)))
      (fun e a b c d =>
        nablaRm04Field (I := I) S (t : Real) x
          (vec5 (I := I) (basis e) (basis a) (basis b) (basis c) (basis d)))
      (fun slots => A x (fun r => basis (slots r)))
      (fun e slots => DA x (Fin.cons (basis e) (fun r => basis (slots r))))
      (fun e a b slots =>
        D3A x (Fin.cons (basis e)
          (Fin.cons (basis a) (Fin.cons (basis b) (fun r => basis (slots r)))))) := by
  classical
  let cov := S.family.connection (t : Real)
  let V : Fin n -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) := fun i =>
    (TensorLieDeriv.exists_cov_zero_at_apply (I := I) cov x (basis i)).choose
  have hVx (i : Fin n) : V i x = basis i :=
    (TensorLieDeriv.exists_cov_zero_at_apply (I := I) cov x (basis i)).choose_spec.1
  have hVcov (i j : Fin n) : (cov (fun y : M => V i y) x) (V j x) = 0 :=
    (TensorLieDeriv.exists_cov_zero_at_apply (I := I) cov x (basis i)).choose_spec.2 (V j)
  intro e a slots
  let tail : Fin q -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) := fun r => V (slots r)
  let leftSlots : Fin (q + 2) -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) := Fin.cons (V e) (Fin.cons (V a) tail)
  let rightSlots : Fin (q + 2) -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) := Fin.cons (V a) (Fin.cons (V e) tail)
  have hleftEval := hD3A.eval_smooth_slots (V e) leftSlots x
  have hrightEval := hD3A.eval_smooth_slots (V e) rightSlots x
  have hleftCorr :
      (∑ i : Fin (q + 2),
          D2A x
            (Function.update (fun j : Fin (q + 2) => leftSlots j x) i
              ((cov (fun y : M => leftSlots i y) x) (V e x)))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hz : (cov (fun y : M => leftSlots i y) x) (V e x) = 0 := by
      refine Fin.cases ?_ (fun i => ?_) i
      · exact hVcov e e
      · refine Fin.cases ?_ (fun i => ?_) i
        · exact hVcov a e
        · exact hVcov (slots i) e
    rw [hz]
    exact (D2A x).map_update_zero _ i
  have hrightCorr :
      (∑ i : Fin (q + 2),
          D2A x
            (Function.update (fun j : Fin (q + 2) => rightSlots j x) i
              ((cov (fun y : M => rightSlots i y) x) (V e x)))) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hz : (cov (fun y : M => rightSlots i y) x) (V e x) = 0 := by
      refine Fin.cases ?_ (fun i => ?_) i
      · exact hVcov a e
      · refine Fin.cases ?_ (fun i => ?_) i
        · exact hVcov e e
        · exact hVcov (slots i) e
    rw [hz]
    exact (D2A x).map_update_zero _ i
  rw [hleftCorr, sub_zero] at hleftEval
  rw [hrightCorr, sub_zero] at hrightEval
  have hleftSlotsX :
      (fun i : Fin (q + 2) => leftSlots i x) =
        metricTraceInput (I := I) (basis e) (basis a)
          (fun r => basis (slots r)) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hVx e
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact hVx a
      · exact hVx (slots i)
  have hrightSlotsX :
      (fun i : Fin (q + 2) => rightSlots i x) =
        metricTraceInput (I := I) (basis a) (basis e)
          (fun r => basis (slots r)) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hVx a
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact hVx e
      · exact hVx (slots i)
  have hleft :
      D3A x (Fin.cons (basis e)
          (Fin.cons (basis e) (Fin.cons (basis a) (fun r => basis (slots r))))) =
        mvfderiv (I := I)
          (fun y : M => D2A y (fun i : Fin (q + 2) => leftSlots i y)) x (basis e) := by
    rw [hVx e, hleftSlotsX] at hleftEval
    exact hleftEval
  have hright :
      D3A x (Fin.cons (basis e)
          (Fin.cons (basis a) (Fin.cons (basis e) (fun r => basis (slots r))))) =
        mvfderiv (I := I)
          (fun y : M => D2A y (fun i : Fin (q + 2) => rightSlots i y)) x (basis e) := by
    rw [hVx e, hrightSlotsX] at hrightEval
    exact hrightEval
  have hleftDiff : MDifferentiableAt I 𝓘(Real, Real)
      (fun y : M => D2A y (fun i : Fin (q + 2) => leftSlots i y)) x :=
    (tensor0SField_eval_smooth_slots_contMDiffAt
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      D2A leftSlots x).mdifferentiableAt (by simp)
  have hrightDiff : MDifferentiableAt I 𝓘(Real, Real)
      (fun y : M => D2A y (fun i : Fin (q + 2) => rightSlots i y)) x :=
    (tensor0SField_eval_smooth_slots_contMDiffAt
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      D2A rightSlots x).mdifferentiableAt (by simp)
  have hfield :
      (fun y : M =>
          D2A y (fun i : Fin (q + 2) => leftSlots i y) -
            D2A y (fun i : Fin (q + 2) => rightSlots i y)) =
        fun y : M =>
          curvatureAction0SAt (I := I) (S.base.rm13 (t : Real)) (A y)
            (V e y) (V a y) (fun r => tail r y) := by
    funext y
    have hl : (fun i : Fin (q + 2) => leftSlots i y) =
        metricTraceInput (I := I) (V e y) (V a y) (fun r => tail r y) := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · rfl
      · refine Fin.cases ?_ (fun i => ?_) i <;> rfl
    have hr : (fun i : Fin (q + 2) => rightSlots i y) =
        metricTraceInput (I := I) (V a y) (V e y) (fun r => tail r y) := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · rfl
      · refine Fin.cases ?_ (fun i => ?_) i <;> rfl
    rw [hl, hr]
    exact hId y (V e y) (V a y) (fun r => tail r y)
  have hderivAction :
      D3A x (Fin.cons (basis e)
            (Fin.cons (basis e) (Fin.cons (basis a) (fun r => basis (slots r))))) -
          D3A x (Fin.cons (basis e)
            (Fin.cons (basis a) (Fin.cons (basis e) (fun r => basis (slots r))))) =
        mvfderiv (I := I)
          (fun y : M =>
            curvatureAction0SAt (I := I) (S.base.rm13 (t : Real)) (A y)
              (V e y) (V a y) (fun r => tail r y)) x (basis e) := by
    rw [hleft, hright, ← hVx e]
    rw [← mvfderiv_sub_at (I := I) (V e x) hleftDiff hrightDiff]
    rw [hfield]
  rw [hderivAction]
  let F : Fin q -> M -> Real := fun r y =>
    S.base.rm04 (t : Real) y
      (vec4 (I := I) (V e y) (V a y) (tail r y)
        (frozenSlotSharpSection (I := I) (S.base.metric (t : Real)) A r tail y))
  have haction :
      (fun y : M =>
          curvatureAction0SAt (I := I) (S.base.rm13 (t : Real)) (A y)
            (V e y) (V a y) (fun r => tail r y)) =
        fun y : M => -∑ r : Fin q, F r y := by
    funext y
    rw [curvatureAction0SAt_eq_rm04_raise (I := I)
      (S.base.metric (t : Real)) (S.base.rm13 (t : Real))
      (S.base.rm04 (t : Real) y)
      (solution_rm04LowersRm13At (I := I) S (t : Real) y)]
    simp only [F, frozenSlotSharpSection_apply, freezeAllBut0SField_apply]
  have hFdiff (r : Fin q) : MDifferentiableAt I 𝓘(Real, Real) (F r) x := by
    let W : Fin 4 -> ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M -> Type _) :=
      ![V e, V a, tail r,
        frozenSlotSharpSection (I := I) (S.base.metric (t : Real)) A r tail]
    have h := (tensor0SField_eval_smooth_slots_contMDiffAt
      (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (S.base.rm04 (t : Real)) W x).mdifferentiableAt (by simp)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards with y
    simp only [F]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hsumfun : (fun y : M => ∑ r : Fin q, F r y) =
      (Finset.univ : Finset (Fin q)).sum F := by
    funext y
    simp [Finset.sum_apply]
  have hderivSum :
      mvfderiv (I := I) (fun y : M => -∑ r : Fin q, F r y) x (basis e) =
        -∑ r : Fin q, mvfderiv (I := I) (F r) x (basis e) := by
    have hneg := mvfderiv_neg_at (I := I)
      (f := fun y : M => ∑ r : Fin q, F r y) (basis e)
      (by
        rw [hsumfun]
        exact MDifferentiableAt.sum (I := I) (t := (Finset.univ : Finset (Fin q))) (f := F)
          (fun r _ => hFdiff r))
    rw [hneg, hsumfun]
    rw [mvfderiv_finset_sum_at (I := I) (Finset.univ : Finset (Fin q))
      F (basis e) (fun r _ => hFdiff r)]
  have hFsummand (r : Fin q) :
      mvfderiv (I := I) (F r) x (basis e) =
        nablaRm04Field (I := I) S (t : Real) x
            (vec5 (I := I) (basis e) (basis e) (basis a) (basis (slots r))
              (frozenSlotSharpSection (I := I)
                (S.base.metric (t : Real)) A r tail x)) +
          S.base.rm04 (t : Real) x
            (vec4 (I := I) (basis e) (basis a) (basis (slots r))
              (cotangentSharp (I := I) (S.base.metric (t : Real)) x
                (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x
                  ((totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
                    1 (S.family.connection (t : Real))
                    (freezeAllBut0SField (I := I) (M := M) A r tail)
                    (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
                      1 (S.family.connection (t : Real)) (by
                        simpa [SolutionFamily.connection, metricCov] using
                          metricCov_smooth (I := I) (M := M) (S.base.metric (t : Real)))
                      (freezeAllBut0SField (I := I) (M := M) A r tail))) x)
                  (basis e)))) := by
    have h := curvatureActionSummand_mvfderiv (I := I) S t x A r
      (V e) (V e) (V a) tail (hVcov e e) (hVcov a e)
      (fun i => hVcov (slots i) e)
    simpa [F, tail, hVx] using h
  have hactionDeriv :
      mvfderiv (I := I)
          (fun y : M =>
            curvatureAction0SAt (I := I) (S.base.rm13 (t : Real)) (A y)
              (V e y) (V a y) (fun r => tail r y)) x (basis e) =
        -∑ r : Fin q,
          (nablaRm04Field (I := I) S (t : Real) x
              (vec5 (I := I) (basis e) (basis e) (basis a) (basis (slots r))
                (frozenSlotSharpSection (I := I)
                  (S.base.metric (t : Real)) A r tail x)) +
            S.base.rm04 (t : Real) x
              (vec4 (I := I) (basis e) (basis a) (basis (slots r))
                (cotangentSharp (I := I) (S.base.metric (t : Real)) x
                  (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x
                    ((totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
                      1 (S.family.connection (t : Real))
                      (freezeAllBut0SField (I := I) (M := M) A r tail)
                      (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
                        1 (S.family.connection (t : Real)) (by
                          simpa [SolutionFamily.connection, metricCov] using
                            metricCov_smooth (I := I) (M := M) (S.base.metric (t : Real)))
                        (freezeAllBut0SField (I := I) (M := M) A r tail))) x)
                    (basis e))))) := by
    rw [haction, hderivSum]
    congr 1
    refine Finset.sum_congr rfl fun r _ => hFsummand r
  rw [hactionDeriv]
  have hFirst (r : Fin q) :
      nablaRm04Field (I := I) S (t : Real) x
          (vec5 (I := I) (basis e) (basis e) (basis a) (basis (slots r))
            (frozenSlotSharpSection (I := I)
              (S.base.metric (t : Real)) A r tail x)) =
        ∑ d : Fin n,
          A x (fun p => basis (Function.update slots r d p)) *
            nablaRm04Field (I := I) S (t : Real) x
              (vec5 (I := I) (basis e) (basis e) (basis a)
                (basis (slots r)) (basis d)) := by
    rw [frozenSlotSharpSection_apply]
    rw [cotangent_sharp_orthonormal_basis_expand (I := I)
      (S.base.metric (t : Real)) basis horth]
    rw [tensor_zero_five_vec_five_sum_last]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [freezeAllBut0SField_apply_vec]
    congr 2
    funext p
    by_cases hp : p = r
    · subst hp
      simp [tail, hVx]
    · simp [tail, hVx, hp]
  have hDBcomponent (r : Fin q) (d : Fin n) :
      (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x
          ((totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            1 (S.family.connection (t : Real))
            (freezeAllBut0SField (I := I) (M := M) A r tail)
            (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
              1 (S.family.connection (t : Real)) (by
                simpa [SolutionFamily.connection, metricCov] using
                  metricCov_smooth (I := I) (M := M) (S.base.metric (t : Real)))
              (freezeAllBut0SField (I := I) (M := M) A r tail))) x)
          (basis e)) (fun _ : Fin 1 => basis d) =
        DA x (Fin.cons (basis e)
          (fun p => basis (Function.update slots r d p))) := by
    let B := freezeAllBut0SField (I := I) (M := M) A r tail
    let DB := totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      1 (S.family.connection (t : Real)) B
      (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
        1 (S.family.connection (t : Real)) (by
          simpa [SolutionFamily.connection, metricCov] using
            metricCov_smooth (I := I) (M := M) (S.base.metric (t : Real))) B)
    change (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x
      (DB x) (basis e)) (fun _ : Fin 1 => basis d) = _
    rw [tensor0S_curry_apply_cons]
    have hfreeze := allBut0SFreezeNabla (I := I)
      (S.family.connection (t : Real)) A r (V e) tail
      (fun i _ => hVcov (slots i) e) (basis d)
    have hDBval :
        DB x (vec2 (I := I) (V e x) (basis d)) =
          totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            1 (S.family.connection (t : Real)) B x
              (vec2 (I := I) (V e x) (basis d)) := by
      rfl
    rw [show Fin.cons (basis e) (fun _ : Fin 1 => basis d) =
        vec2 (I := I) (basis e) (basis d) by
      funext i
      fin_cases i <;> rfl]
    rw [← hVx e, hDBval]
    change totalNabla0SFun (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 1 (S.family.connection (t : Real))
        (freezeAllBut0SField (I := I) (M := M) A r tail) x
        (vec2 (I := I) (V e x) (basis d)) = _ at hfreeze
    rw [hfreeze]
    rw [totalNabla0SFun_apply_section (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) q (S.family.connection (t : Real)) (V e) A x
      (Function.update (fun i : Fin q => tail i x) r (basis d))]
    rw [← hDA (V e) x
      (Function.update (fun i : Fin q => tail i x) r (basis d))]
    congr 1
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · by_cases hi : i = r
      · subst hi
        simp
      · simp [tail, hVx, hi]
  have hSecond (r : Fin q) :
      S.base.rm04 (t : Real) x
          (vec4 (I := I) (basis e) (basis a) (basis (slots r))
            (cotangentSharp (I := I) (S.base.metric (t : Real)) x
              (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x
                ((totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
                  1 (S.family.connection (t : Real))
                  (freezeAllBut0SField (I := I) (M := M) A r tail)
                  (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
                    1 (S.family.connection (t : Real)) (by
                      simpa [SolutionFamily.connection, metricCov] using
                        metricCov_smooth (I := I) (M := M) (S.base.metric (t : Real)))
                    (freezeAllBut0SField (I := I) (M := M) A r tail))) x)
                (basis e)))) =
        ∑ d : Fin n,
          DA x (Fin.cons (basis e)
              (fun p => basis (Function.update slots r d p))) *
            S.base.rm04 (t : Real) x
              (vec4 (I := I) (basis e) (basis a) (basis (slots r)) (basis d)) := by
    rw [cotangent_sharp_orthonormal_basis_expand (I := I)
      (S.base.metric (t : Real)) basis horth]
    rw [tensor_zero_four_vec_four_sum_last]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hDBcomponent r d]
  have hFirstSkew (r : Fin q) :
      -(nablaRm04Field (I := I) S (t : Real) x
          (vec5 (I := I) (basis e) (basis e) (basis a) (basis (slots r))
            (frozenSlotSharpSection (I := I)
              (S.base.metric (t : Real)) A r tail x))) =
        ∑ d : Fin n,
          nablaRm04Field (I := I) S (t : Real) x
              (vec5 (I := I) (basis e) (basis e) (basis a)
                (basis d) (basis (slots r))) *
            A x (fun p => basis (Function.update slots r d p)) := by
    rw [hFirst r, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hNablaSkewLast e e a (slots r) d]
    ring
  have hSecondSkew (r : Fin q) :
      -(S.base.rm04 (t : Real) x
          (vec4 (I := I) (basis e) (basis a) (basis (slots r))
            (cotangentSharp (I := I) (S.base.metric (t : Real)) x
              (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x
                ((totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
                  1 (S.family.connection (t : Real))
                  (freezeAllBut0SField (I := I) (M := M) A r tail)
                  (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
                    1 (S.family.connection (t : Real)) (by
                      simpa [SolutionFamily.connection, metricCov] using
                        metricCov_smooth (I := I) (M := M) (S.base.metric (t : Real)))
                    (freezeAllBut0SField (I := I) (M := M) A r tail))) x)
                (basis e))))) =
        ∑ d : Fin n,
          S.base.rm04 (t : Real) x
              (vec4 (I := I) (basis e) (basis a) (basis d) (basis (slots r))) *
            DA x (Fin.cons (basis e)
              (fun p => basis (Function.update slots r d p))) := by
    rw [hSecond r, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hSkewLast e a (slots r) d]
    ring
  have hHalfFirst := half_curvature_skew_action_eq_slots
    (fun i j k l =>
      nablaRm04Field (I := I) S (t : Real) x
        (vec5 (I := I) (basis e) (basis i) (basis j) (basis k) (basis l)))
    (fun indices => A x (fun r => basis (indices r)))
    (hNablaSkewLast e) e a slots
  have hHalfSecond := half_curvature_skew_action_eq_slots
    (fun i j k l =>
      S.base.rm04 (t : Real) x
        (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
    (fun indices => DA x (Fin.cons (basis e) (fun r => basis (indices r))))
    hSkewLast e a slots
  rw [mul_add, hHalfFirst, hHalfSecond]
  rw [← Finset.sum_neg_distrib]
  calc
    (∑ r : Fin q,
        -(nablaRm04Field (I := I) S (t : Real) x
            (vec5 (I := I) (basis e) (basis e) (basis a) (basis (slots r))
              (frozenSlotSharpSection (I := I)
                (S.base.metric (t : Real)) A r tail x)) +
          S.base.rm04 (t : Real) x
            (vec4 (I := I) (basis e) (basis a) (basis (slots r))
              (cotangentSharp (I := I) (S.base.metric (t : Real)) x
                (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x
                  ((totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
                    1 (S.family.connection (t : Real))
                    (freezeAllBut0SField (I := I) (M := M) A r tail)
                    (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
                      1 (S.family.connection (t : Real)) (by
                        simpa [SolutionFamily.connection, metricCov] using
                          metricCov_smooth (I := I) (M := M) (S.base.metric (t : Real)))
                      (freezeAllBut0SField (I := I) (M := M) A r tail))) x)
                  (basis e)))))) =
      ∑ r : Fin q,
        (-(nablaRm04Field (I := I) S (t : Real) x
            (vec5 (I := I) (basis e) (basis e) (basis a) (basis (slots r))
              (frozenSlotSharpSection (I := I)
                (S.base.metric (t : Real)) A r tail x))) +
          -(S.base.rm04 (t : Real) x
            (vec4 (I := I) (basis e) (basis a) (basis (slots r))
              (cotangentSharp (I := I) (S.base.metric (t : Real)) x
                (tensor0SCurry (I := I) (𝕜 := Real) (M := M) 1 x
                  ((totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
                    1 (S.family.connection (t : Real))
                    (freezeAllBut0SField (I := I) (M := M) A r tail)
                    (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
                      1 (S.family.connection (t : Real)) (by
                        simpa [SolutionFamily.connection, metricCov] using
                          metricCov_smooth (I := I) (M := M) (S.base.metric (t : Real)))
                      (freezeAllBut0SField (I := I) (M := M) A r tail))) x)
                  (basis e)))))) := by
        refine Finset.sum_congr rfl fun r _ => by ring
    _ = ∑ r : Fin q,
        ((∑ d : Fin n,
            nablaRm04Field (I := I) S (t : Real) x
                (vec5 (I := I) (basis e) (basis e) (basis a)
                  (basis d) (basis (slots r))) *
              A x (fun p => basis (Function.update slots r d p))) +
          ∑ d : Fin n,
            S.base.rm04 (t : Real) x
                (vec4 (I := I) (basis e) (basis a) (basis d) (basis (slots r))) *
              DA x (Fin.cons (basis e)
                (fun p => basis (Function.update slots r d p)))) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hFirstSkew r, hSecondSkew r]
    _ =
        (∑ r : Fin q, ∑ d : Fin n,
          nablaRm04Field (I := I) S (t : Real) x
              (vec5 (I := I) (basis e) (basis e) (basis a)
                (basis d) (basis (slots r))) *
            A x (fun p => basis (Function.update slots r d p))) +
          ∑ r : Fin q, ∑ d : Fin n,
            S.base.rm04 (t : Real) x
                (vec4 (I := I) (basis e) (basis a) (basis d) (basis (slots r))) *
              DA x (Fin.cons (basis e)
                (fun p => basis (Function.update slots r d p))) := by
        rw [Finset.sum_add_distrib]

theorem covariantTensorSecondDerivativeCommutatorComponents_of_orthonormalBasis
    {n q : Nat} {x : M}
    (g : SmoothRiemannianMetric I M)
    (Rm13 : Tensor13Section (I := I) (M := M))
    (Rm04 : Tensor04At (I := I) (M := M) x)
    (hLower : Rm04LowersRm13At (I := I) g x (Rm13 x) Rm04)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) q x)
    (D2A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (q + 2) x)
    (hId : Tensor0SRicciIdentityAt (I := I) Rm13 A D2A)
    (hSkewLast : forall a b c d,
      Rm04 (vec4 (I := I) (basis a) (basis b) (basis c) (basis d)) =
        -Rm04 (vec4 (I := I) (basis a) (basis b) (basis d) (basis c))) :
    covariantTensorSecondDerivativeCommutatorComponents
      (fun a b c d =>
        Rm04 (vec4 (I := I) (basis a) (basis b) (basis c) (basis d)))
      (fun slots => A (fun r => basis (slots r)))
      (fun a b slots =>
        D2A (Fin.cons (basis a) (Fin.cons (basis b) (fun r => basis (slots r))))) := by
  classical
  intro a b slots
  change
    D2A (Fin.cons (basis a) (Fin.cons (basis b) (fun r => basis (slots r)))) -
        D2A (Fin.cons (basis b) (Fin.cons (basis a) (fun r => basis (slots r)))) =
      (1 / 2 : Real) * ∑ c : Fin n, ∑ d : Fin n,
        Rm04 (vec4 (I := I) (basis a) (basis b) (basis d) (basis c)) *
          covariantTensorSkewAction
            (fun slots => A (fun r => basis (slots r))) c d slots
  calc
      D2A (Fin.cons (basis a) (Fin.cons (basis b) (fun r => basis (slots r)))) -
          D2A (Fin.cons (basis b) (Fin.cons (basis a) (fun r => basis (slots r)))) =
        curvatureAction0SAt (I := I) Rm13 A (basis a) (basis b)
          (fun r => basis (slots r)) := by
            have hinputA :
                metricTraceInput (I := I) (basis a) (basis b)
                    (fun r => basis (slots r)) =
                  Fin.cons (basis a) (Fin.cons (basis b) (fun r => basis (slots r))) := by
              funext r
              refine Fin.cases ?_ (fun r => ?_) r
              · rfl
              · refine Fin.cases ?_ (fun r => ?_) r
                · rfl
                · rfl
            have hinputB :
                metricTraceInput (I := I) (basis b) (basis a)
                    (fun r => basis (slots r)) =
                  Fin.cons (basis b) (Fin.cons (basis a) (fun r => basis (slots r))) := by
              funext r
              refine Fin.cases ?_ (fun r => ?_) r
              · rfl
              · refine Fin.cases ?_ (fun r => ?_) r
                · rfl
                · rfl
            simpa only [hinputA, hinputB] using
              hId (basis a) (basis b) (fun r => basis (slots r))
      _ = -∑ r : Fin q, ∑ d : Fin n,
          A (fun p => basis (Function.update slots r d p)) *
            Rm04 (vec4 (I := I) (basis a) (basis b) (basis (slots r)) (basis d)) :=
        curvatureAction0SAt_orthoBasis_eq_sum
          (I := I) g Rm13 Rm04 hLower basis horth A a b slots
      _ = ∑ r : Fin q, ∑ d : Fin n,
          Rm04 (vec4 (I := I) (basis a) (basis b) (basis d) (basis (slots r))) *
            A (fun p => basis (Function.update slots r d p)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [hSkewLast a b (slots r) d]
        ring
      _ = (1 / 2 : Real) * ∑ c : Fin n, ∑ d : Fin n,
          Rm04 (vec4 (I := I) (basis a) (basis b) (basis d) (basis c)) *
            covariantTensorSkewAction
              (fun slots => A (fun r => basis (slots r))) c d slots := by
        symm
        exact half_curvature_skew_action_eq_slots
          (fun i j k l =>
            Rm04 (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
          (fun indices => A (fun r => basis (indices r))) hSkewLast a b slots

theorem tensorGradientRicciIdentityComponents_of_orthonormalBasis
    {n q : Nat} {x : M}
    (g : SmoothRiemannianMetric I M)
    (Rm13 : Tensor13Section (I := I) (M := M))
    (Rm04 : Tensor04At (I := I) (M := M) x)
    (hLower : Rm04LowersRm13At (I := I) g x (Rm13 x) Rm04)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : forall i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (DA : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (q + 1) x)
    (D3A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (q + 3) x)
    (hId : Tensor0SRicciIdentityAt (I := I) Rm13 DA D3A)
    (hSkewLast : forall a b c d,
      Rm04 (vec4 (I := I) (basis a) (basis b) (basis c) (basis d)) =
        -Rm04 (vec4 (I := I) (basis a) (basis b) (basis d) (basis c))) :
    tensorGradientRicciIdentityComponents
      (fun a b c d =>
        Rm04 (vec4 (I := I) (basis a) (basis b) (basis c) (basis d)))
      (fun e slots => DA (Fin.cons (basis e) (fun r => basis (slots r))))
      (fun e f d slots =>
        D3A (Fin.cons (basis e)
          (Fin.cons (basis f) (Fin.cons (basis d) (fun r => basis (slots r)))))) := by
  have hcomm :=
    covariantTensorSecondDerivativeCommutatorComponents_of_orthonormalBasis
      (I := I) g Rm13 Rm04 hLower basis horth DA D3A hId hSkewLast
  intro e a slots
  have hslots :
      (fun r : Fin (q + 1) =>
        basis ((Fin.cons e slots : Fin (q + 1) -> Fin n) r)) =
        Fin.cons (basis e) (fun r => basis (slots r)) := by
    funext r
    refine Fin.cases ?_ (fun r => ?_) r
    · rfl
    · rfl
  have hDA :
      prependCovariantDerivativeComponents
          (fun d slots => DA (Fin.cons (basis d) (fun r => basis (slots r)))) =
        fun slots : Fin (q + 1) -> Fin n => DA (fun r => basis (slots r)) := by
    funext b
    rw [prependCovariantDerivativeComponents]
    congr 1
    funext r
    refine Fin.cases ?_ (fun r => ?_) r
    · rfl
    · rfl
  rw [hDA]
  simpa only [hslots] using hcomm e a (Fin.cons e slots)

end DifferentialGeometry.PDE.RicciFlow
