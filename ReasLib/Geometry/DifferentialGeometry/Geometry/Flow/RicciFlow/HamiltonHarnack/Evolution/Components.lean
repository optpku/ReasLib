/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Evolution.Fields

/-! # Hamilton's reaction terms in an orthonormal frame -/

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

private theorem connectionVariationRicciFirstField_apply_orthonormal
    [T2Space M]
    {n : Nat}
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (a b c : Fin n) :
    connectionVariationRicciFirstField g x
        (vec3 (basis a) (basis b) (basis c)) =
      ∑ p : Fin n,
        ricciFlowConnectionVariationField g x
            (vec3 (basis a) (basis c) (basis p)) *
          metricRicci g x
            (vec2 (basis p) (basis b)) := by
  classical
  rw [connectionVariationRicciFirstField,
    metricTraceFirstTwoField_apply_orthonormal g basis horth]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply,
    tensor0SField_product_apply]
  congr 2 <;> funext q <;> fin_cases q <;> rfl

private theorem connectionVariationRicciSecondField_apply_orthonormal
    [T2Space M]
    {n : Nat}
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (a b c : Fin n) :
    connectionVariationRicciSecondField g x
        (vec3 (basis a) (basis b) (basis c)) =
      ∑ p : Fin n,
        ricciFlowConnectionVariationField g x
            (vec3 (basis b) (basis c) (basis p)) *
          metricRicci g x
            (vec2 (basis p) (basis a)) := by
  classical
  rw [connectionVariationRicciSecondField,
    metricTraceFirstTwoField_apply_orthonormal g basis horth]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply,
    tensor0SField_product_apply]
  congr 2 <;> funext q <;> fin_cases q <;> rfl

theorem HamiltonHarnack.hamiltonPTimeDerivativeField_apply_orthonormal
    [T2Space M]
    {n : Nat}
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (a b c : Fin n) :
    hamiltonPTimeDerivativeField g x
        (vec3 (basis a) (basis b) (basis c)) =
      metricNablaRicciTimeDerivativeField g x
          (vec3 (basis a) (basis b) (basis c)) -
        metricNablaRicciTimeDerivativeField g x
          (vec3 (basis b) (basis a) (basis c)) -
        ∑ p : Fin n,
          ricciFlowConnectionVariationField g x
              (vec3 (basis a) (basis c) (basis p)) *
            metricRicci g x
              (vec2 (basis p) (basis b)) +
        ∑ p : Fin n,
          ricciFlowConnectionVariationField g x
              (vec3 (basis b) (basis c) (basis p)) *
            metricRicci g x
              (vec2 (basis p) (basis a)) := by
  rw [hamiltonPTimeDerivativeField]
  simp only [ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.coe_sub,
    Pi.sub_apply, Tensor0SSpace.add_apply, Tensor0SSpace.sub_apply,
    Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
  rw [connectionVariationRicciFirstField_apply_orthonormal
    g basis horth,
    connectionVariationRicciSecondField_apply_orthonormal
      g basis horth]
  have hswap :
      (fun q => vec3 (basis a) (basis b) (basis c)
        ((Equiv.swap (0 : Fin 3) 1) q)) =
        vec3 (basis b) (basis a) (basis c) := by
    funext q
    fin_cases q <;> rfl
  rw [hswap]

private theorem hamiltonPRoughLaplacianField_apply_orthonormal
    [T2Space M]
    {n : Nat}
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (a b c : Fin n) :
    hamiltonPRoughLaplacianField g x
        (vec3 (basis a) (basis b) (basis c)) =
      ∑ d : Fin n,
        hamiltonNabla2PField g x
          (vec5 (basis d) (basis d) (basis a) (basis b) (basis c)) := by
  rw [hamiltonPRoughLaplacianField,
    metricTraceFirstTwoField_apply_orthonormal g basis horth]
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  funext q
  fin_cases q <;> rfl

theorem HamiltonHarnack.hamiltonDivPRoughLaplacianField_apply_orthonormal
    [T2Space M]
    {n : Nat}
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (a b : Fin n) :
    hamiltonDivPRoughLaplacianField g x
        (vec2 (basis a) (basis b)) =
      ∑ c : Fin n,
        roughLaplacianCovariantDerivativeComponents
          (fun i j k slots => hamiltonNabla3PField g x
            (Fin.cons (basis i)
              (vec5 (basis j) (basis k)
                (basis (slots 0)) (basis (slots 1)) (basis (slots 2)))))
          c (fun r : Fin 3 => if r = 0 then c else if r = 1 then a else b) := by
  rw [hamiltonDivPRoughLaplacianField,
    metricTraceFirstTwoField_apply_orthonormal g basis horth]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [metricTraceFirstTwoField_apply_orthonormal g basis horth,
    roughLaplacianCovariantDerivativeComponents]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  funext r
  fin_cases r <;> rfl

theorem HamiltonHarnack.hamiltonPHeatField_apply_orthonormal
    [T2Space M]
    {n : Nat}
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (a b c : Fin n) :
    hamiltonPHeatField g x
        (vec3 (basis a) (basis b) (basis c)) =
      hamiltonPTimeDerivativeField g x
          (vec3 (basis a) (basis b) (basis c)) +
        ricciPActionField g x
          (vec3 (basis a) (basis b) (basis c)) -
        ∑ d : Fin n,
          hamiltonNabla2PField g x
            (vec5 (basis d) (basis d) (basis a) (basis b) (basis c)) := by
  rw [hamiltonPHeatField]
  simp only [ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.coe_sub,
    Pi.sub_apply, Tensor0SSpace.add_apply, Tensor0SSpace.sub_apply]
  rw [hamiltonPRoughLaplacianField_apply_orthonormal g basis horth]

set_option maxHeartbeats 600000 in
theorem HamiltonHarnack.hamiltonCurvatureRicciRoughLaplacianField_apply_orthonormal
    [T2Space M]
    {n : Nat}
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (a b : Fin n) :
    hamiltonCurvatureRicciRoughLaplacianField g x
        (vec2 (basis a) (basis b)) =
      ∑ c : Fin n, ∑ d : Fin n,
        ((∑ e : Fin n,
            metricNabla2Rm04Field g x
              (vec6 (basis e) (basis e)
                (basis a) (basis c) (basis d) (basis b))) *
            metricRicci g x
              (vec2 (basis c) (basis d)) +
          metricRm04 g x
              (vec4 (basis a) (basis c) (basis d) (basis b)) *
            (∑ e : Fin n,
              metricNabla2Ric g x
                (vec4 (basis e) (basis e) (basis c) (basis d))) +
          2 * ∑ e : Fin n,
            metricNablaRm04Field g x
                (vec5 (basis e)
                  (basis a) (basis c) (basis d) (basis b)) *
              metricNablaRic g x
                (vec3 (basis e) (basis c) (basis d))) := by
  rw [hamiltonCurvatureRicciRoughLaplacianField, hamiltonNabla2CurvatureRicciField,
    hamiltonNablaCurvatureRicciField, hamiltonCurvatureRicciField,
    metricNabla0S_doubleTrace, metricNabla0S_doubleTrace,
    metricTraceFirstTwoField_apply_orthonormal g basis horth]
  simp_rw [metricDoubleTrace_apply_orthonormal g basis horth]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have regroup (X Y Z : ℝ) : X + Z + 2 * Y = (X + Y) + (Y + Z) := by ring
  rw [regroup]
  simp only [metricNabla0S_product, metricNabla0S_add, metricNabla0S_domDomCongr,
    ContMDiffSection.coe_add, Pi.add_apply, Tensor0SSpace.add_apply,
    Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply,
    tensor0SField_product_apply]
  congr 4 <;> funext i <;> fin_cases i <;> rfl

theorem HamiltonHarnack.hamiltonNablaRicciSquareField_apply_orthonormal
    [T2Space M]
    {n : Nat}
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (a b c : Fin n) :
    hamiltonNablaRicciSquareField g x
        (vec3 (basis a) (basis b) (basis c)) =
      ∑ d : Fin n,
        (metricNablaRic g x
              (vec3 (basis a) (basis b) (basis d)) *
            metricRicci g x
              (vec2 (basis d) (basis c)) +
          metricRicci g x
              (vec2 (basis b) (basis d)) *
            metricNablaRic g x
              (vec3 (basis a) (basis d) (basis c))) := by
  rw [hamiltonNablaRicciSquareField, hamiltonRicciSquareField,
    metricNabla0S_trace, metricNabla0S_domDomCongr, metricNabla0S_product, metricTraceFirstTwoField_apply_orthonormal g basis horth]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [ContMDiffSection.coe_add, Pi.add_apply, Tensor0SSpace.add_apply,
    Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply,
    tensor0SField_product_apply]
  congr 3 <;> funext i <;> fin_cases i <;> rfl

theorem HamiltonHarnack.hamiltonNablaCurvatureRicciField_apply_orthonormal
    [T2Space M]
    {n : Nat}
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (a b c : Fin n) :
    hamiltonNablaCurvatureRicciField g x
        (vec3 (basis a) (basis b) (basis c)) =
      ∑ d : Fin n, ∑ e : Fin n,
        (metricNablaRm04Field g x
              (vec5 (basis a) (basis b) (basis d) (basis e) (basis c)) *
            metricRicci g x
              (vec2 (basis d) (basis e)) +
          metricRm04 g x
              (vec4 (basis b) (basis d) (basis e) (basis c)) *
            metricNablaRic g x
              (vec3 (basis a) (basis d) (basis e))) := by
  rw [hamiltonNablaCurvatureRicciField, hamiltonCurvatureRicciField,
    metricNabla0S_doubleTrace, metricNabla0S_product, metricDoubleTrace_apply_orthonormal g basis horth]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
  simp only [ContMDiffSection.coe_add, Pi.add_apply, Tensor0SSpace.add_apply,
    Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply,
    tensor0SField_product_apply]
  congr 3 <;> funext i <;> fin_cases i <;> rfl

theorem HamiltonHarnack.ricciPActionField_apply_orthonormal
    [T2Space M]
    {n : Nat}
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (a b c : Fin n) :
    ricciPActionField g x
        (vec3 (basis a) (basis b) (basis c)) =
      (∑ p : Fin n,
        metricRicci g x
            (vec2 (basis a) (basis p)) *
          hamiltonPField g x
            (vec3 (basis p) (basis b) (basis c))) +
        (∑ p : Fin n,
          metricRicci g x
              (vec2 (basis b) (basis p)) *
            hamiltonPField g x
              (vec3 (basis a) (basis p) (basis c))) +
        ∑ p : Fin n,
          metricRicci g x
              (vec2 (basis c) (basis p)) *
            hamiltonPField g x
              (vec3 (basis a) (basis b) (basis p)) := by
  simp only [ricciPActionField, ricciPContractionField, metricTraceFirstTwoField_apply_orthonormal g basis horth,
    ContMDiffSection.coe_add, Pi.add_apply, Tensor0SSpace.add_apply,
    Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply,
    Nat.reduceAdd]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  all_goals
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [tensor0SField_product_apply]
    congr 2 <;> funext i <;> fin_cases i <;> rfl

private theorem metricNabla_ricciPActionField_apply_orthonormal
    [T2Space M]
    {n : Nat}
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (q a b c : Fin n) :
    metricNabla0S g (ricciPActionField g) x
        (vec4 (basis q) (basis a) (basis b) (basis c)) =
      ((∑ p : Fin n,
        metricNablaRic g x
            (vec3 (basis q) (basis a) (basis p)) *
          hamiltonPField g x
            (vec3 (basis p) (basis b) (basis c))) +
      (∑ p : Fin n,
        metricNablaRic g x
            (vec3 (basis q) (basis b) (basis p)) *
          hamiltonPField g x
            (vec3 (basis a) (basis p) (basis c))) +
      ∑ p : Fin n,
        metricNablaRic g x
            (vec3 (basis q) (basis c) (basis p)) *
          hamiltonPField g x
            (vec3 (basis a) (basis b) (basis p))) +
      ((∑ p : Fin n,
        metricRicci g x
            (vec2 (basis a) (basis p)) *
          hamiltonNablaPField g x
            (vec4 (basis q) (basis p) (basis b) (basis c))) +
      (∑ p : Fin n,
        metricRicci g x
            (vec2 (basis b) (basis p)) *
          hamiltonNablaPField g x
            (vec4 (basis q) (basis a) (basis p) (basis c))) +
      ∑ p : Fin n,
        metricRicci g x
            (vec2 (basis c) (basis p)) *
          hamiltonNablaPField g x
            (vec4 (basis q) (basis a) (basis b) (basis p))) := by
  simp only [ricciPActionField, ricciPContractionField, metricNabla0S_add,
    metricNabla0S_trace, metricNabla0S_domDomCongr, metricNabla0S_product,
    metricTraceFirstTwoField_apply_orthonormal g basis horth,
    ContMDiffSection.coe_add, Pi.add_apply, Tensor0SSpace.add_apply,
    Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply,
    Nat.reduceAdd]
  conv_rhs =>
    rw [add_add_add_comm]
    lhs
    rw [add_add_add_comm]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  all_goals
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [tensor0SField_product_apply, tensor0SField_product_apply]
    congr 3 <;> funext i <;> fin_cases i <;> rfl

theorem HamiltonHarnack.hamiltonPEvolutionReactionField_apply_orthonormal
    [T2Space M]
    {n : Nat}
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (a b c : Fin n) :
    hamiltonPEvolutionReactionField g x
        (vec3 (basis a) (basis b) (basis c)) =
      hamiltonPEvolutionReactionComponent
        (fun i j k l => metricRm04 g x
          (vec4 (basis i) (basis j) (basis k) (basis l)))
        (fun i j => metricRicci g x
          (vec2 (basis i) (basis j)))
        (fun i j k l m => metricNablaRm04Field g x
          (vec5 (basis i) (basis j) (basis k) (basis l) (basis m)))
        (fun i j k => metricNablaRic g x
          (vec3 (basis i) (basis j) (basis k))) a b c := by
  have hP (i j k : Fin n) :
      hamiltonPComponent (fun i j k => metricNablaRic g x
        (vec3 (basis i) (basis j) (basis k))) i j k =
      hamiltonPField g x (vec3 (basis i) (basis j) (basis k)) := by
    rw [hamiltonPField_apply, hamiltonPAt_apply]
    rfl
  simp only [hamiltonPEvolutionReactionField, hamiltonPEvolutionReactionComponent,
    hP, metricDoubleTrace_apply_orthonormal g basis horth,
    ContMDiffSection.coe_sub, Pi.sub_apply, Tensor0SSpace.sub_apply,
    ContMDiffSection.coe_smul, Pi.smul_apply, Tensor0SSpace.smul_apply, smul_eq_mul,
    ContMDiffSection.coe_add, Pi.add_apply, Tensor0SSpace.add_apply,
    tensor0SField_product_apply]
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  all_goals
    apply congrArg ((2 : ℝ) * ·)
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
    congr 2 <;> funext i <;> fin_cases i <;> rfl

set_option maxHeartbeats 650000 in
theorem HamiltonHarnack.hamiltonNablaPEvolutionReactionField_apply_orthonormal
    [T2Space M]
    {n : Nat}
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (q a b c : Fin n) :
    metricNabla0S g (hamiltonPEvolutionReactionField g) x
        (vec4 (basis q) (basis a) (basis b) (basis c)) =
      hamiltonNablaPEvolutionReactionComponent
        (fun i j k l => metricRm04 g x
          (vec4 (basis i) (basis j) (basis k) (basis l)))
        (fun i j => metricRicci g x
          (vec2 (basis i) (basis j)))
        (fun i j k l m => metricNablaRm04Field g x
          (vec5 (basis i) (basis j) (basis k) (basis l) (basis m)))
        (fun i j k => metricNablaRic g x
          (vec3 (basis i) (basis j) (basis k)))
        (fun i j k l m r => metricNabla2Rm04Field g x
          (vec6 (basis i) (basis j) (basis k) (basis l) (basis m) (basis r)))
        (fun i j k l => hamiltonNablaPField g x
          (vec4 (basis i) (basis j) (basis k) (basis l))) q a b c := by
  have hP (i j k : Fin n) :
      hamiltonPComponent (fun i j k => metricNablaRic g x
        (vec3 (basis i) (basis j) (basis k))) i j k =
      hamiltonPField g x (vec3 (basis i) (basis j) (basis k)) := by
    rw [hamiltonPField_apply, hamiltonPAt_apply]
    rfl
  simp only [hamiltonPEvolutionReactionField, hamiltonNablaPEvolutionReactionComponent,
    metricNabla0S_sub, metricNabla0S_add, metricNabla0S_smul,
    metricNabla0S_doubleTrace, metricNabla0S_product,
    hP, metricDoubleTrace_apply_orthonormal g basis horth,
    ContMDiffSection.coe_sub, Pi.sub_apply, Tensor0SSpace.sub_apply,
    ContMDiffSection.coe_smul, Pi.smul_apply, Tensor0SSpace.smul_apply, smul_eq_mul,
    ContMDiffSection.coe_add, Pi.add_apply, Tensor0SSpace.add_apply,
    Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply,
    tensor0SField_product_apply]
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  all_goals
    apply congrArg ((2 : ℝ) * ·)
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
    congr 3 <;> funext i <;> fin_cases i <;> rfl

theorem HamiltonHarnack.metricNablaRoughRicciField_apply_orthonormal
    [T2Space M]
    {n : Nat}
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (a b c : Fin n) :
    metricNablaRoughRicciField g x
        (vec3 (basis a) (basis b) (basis c)) =
      ∑ e : Fin n, metricNabla3RicField g x
        (vec5 (basis a) (basis e) (basis e) (basis b) (basis c)) := by
  rw [metricNablaRoughRicciField, metricTraceFirstTwoField_apply_orthonormal g basis horth]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem HamiltonHarnack.uhlenbeckNablaHeatPComponent_eq_hamiltonPHeatFieldNabla_of_orthonormal
    [T2Space M]
    {n : Nat}
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (q a b c : Fin n) :
    uhlenbeckNablaHeatPComponent
        (fun i j => metricRicci g x
          (vec2 (basis i) (basis j)))
        (fun i j k => metricNablaRic g x
          (vec3 (basis i) (basis j) (basis k)))
        (fun i j k l => hamiltonNablaPField g x
          (vec4 (basis i) (basis j) (basis k) (basis l)))
        (fun i j k l => hamiltonNablaPTimeDerivativeField g x
          (vec4 (basis i) (basis j) (basis k) (basis l)))
        (fun i j k l m r => hamiltonNabla3PField g x
          (Fin.cons (basis i)
            (vec5 (basis j) (basis k) (basis l) (basis m) (basis r))))
        q a b c =
      totalNabla0SFun (I := I) (M := M)
          3 (metricCov g) (hamiltonPHeatField g) x
        (vec4 (basis q) (basis a) (basis b) (basis c)) := by
  rw [uhlenbeckNablaHeatPComponent, ← metricNabla0S_apply, hamiltonPHeatField,
    metricNabla0S_sub, metricNabla0S_add, hamiltonPRoughLaplacianField, metricNabla0S_trace]
  simp only [uhlenbeckCovariantDerivativeOfTimeDerivative,
    covariantDerivativeRoughLaplacianComponents,
    ContMDiffSection.coe_add, ContMDiffSection.coe_sub, Pi.add_apply, Pi.sub_apply,
    Tensor0SSpace.add_apply, Tensor0SSpace.sub_apply]
  rw [metricNabla_ricciPActionField_apply_orthonormal g basis horth,
    metricTraceFirstTwoField_apply_orthonormal g basis horth]
  simp only [Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
  have hTrace (d : Fin n) :
      (fun i => metricTraceInput (basis d) (basis d)
          (vec4 (basis q) (basis a) (basis b) (basis c))
            (traceNablaShuffle 3 i)) =
        Fin.cons (basis q)
          (vec5 (basis d) (basis d) (basis a) (basis b) (basis c)) := by
    funext i
    fin_cases i <;> rfl
  simp_rw [hTrace]
  simp [hamiltonPComponent, Function.update_apply,
    covariantTensorNablaRicciSlotAction, covariantTensorRicciSlotAction]
  simp [Fin.sum_univ_three, ← add_assoc,
    hamiltonNablaPTimeDerivativeField, hamiltonNabla3PField]

theorem HamiltonHarnack.hamiltonPHeatComponent_eq_hamiltonPHeatField_of_orthonormal
    [T2Space M]
    {n : Nat}
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (a b c : Fin n) :
    hamiltonPHeatComponent
        (fun i j => metricRicci g x
          (vec2 (basis i) (basis j)))
        (fun i j k => metricNablaRic g x
          (vec3 (basis i) (basis j) (basis k)))
        (fun i j k => metricNablaRicciTimeDerivativeField g x
          (vec3 (basis i) (basis j) (basis k)))
        (fun i j k l m => metricNabla3RicField g x
          (vec5 (basis i) (basis j) (basis k) (basis l) (basis m))) a b c =
      hamiltonPHeatField g x
        (vec3 (basis a) (basis b) (basis c)) := by
  rw [hamiltonPHeatComponent, hamiltonPHeatField_apply_orthonormal
    g basis horth]
  simp only [uhlenbeckHeatNablaRicciComponent,
    uhlenbeckTimeDerivativeOfCovariantDerivative,
    roughLaplacianCovariantDerivativeComponents,
    covariantTensorRicciSlotAction]
  rw [hamiltonPTimeDerivativeField_apply_orthonormal g basis horth,
    ricciPActionField_apply_orthonormal g basis horth,
    hamiltonNabla2PField_eq_expected g]
  simp only [hamiltonNabla2PExpectedField, ContMDiffSection.coe_sub, Pi.sub_apply,
    Tensor0SSpace.sub_apply, Tensor0SField.domDomCongr_apply,
    Tensor0SSpace.domDomCongr_apply]
  have hConnection (i j k : Fin n) :
      ricciFlowConnectionVariationOrthonormal
          (fun p q r => metricNablaRic g x
            (vec3 (basis p) (basis q) (basis r))) i j k =
        ricciFlowConnectionVariationOrthonormal
          (fun p q r => metricNablaRic g x
            (vec3 (basis p) (basis q) (basis r))) j i k := by
    unfold ricciFlowConnectionVariationOrthonormal
    change
      -metricNablaRic g x
            (vec3 (basis i) (basis j) (basis k)) -
          metricNablaRic g x
            (vec3 (basis j) (basis i) (basis k)) +
        metricNablaRic g x
            (vec3 (basis k) (basis i) (basis j)) =
        -metricNablaRic g x
            (vec3 (basis j) (basis i) (basis k)) -
          metricNablaRic g x
            (vec3 (basis i) (basis j) (basis k)) +
        metricNablaRic g x
            (vec3 (basis k) (basis j) (basis i))
    rw [metricNablaRic_last_two_symm g x
      (basis k) (basis i) (basis j)]
    ring
  have hRic (i j : Fin n) :
      metricRicci g x
          (vec2 (basis i) (basis j)) =
        metricRicci g x
          (vec2 (basis j) (basis i)) :=
    metricRicciAt_symm g x (basis i) (basis j)
  have htraceSwap (d : Fin n) :
      (fun i => vec5 (basis d) (basis d) (basis a) (basis b) (basis c)
          (frontExtendEquiv (Equiv.swap (1 : Fin 4) 2) i)) =
        vec5 (basis d) (basis d) (basis b) (basis a) (basis c) := by
    funext i
    fin_cases i <;> rfl
  simp only [Fin.sum_univ_two, Function.update_apply, Fin.isValue,
    ↓reduceIte, one_ne_zero, zero_ne_one]
  simp_rw [ricciFlowConnectionVariationField_apply,
    hamiltonPField_apply, hamiltonPAt_apply]
  simp_rw [htraceSwap]
  simp_rw [hConnection]
  simp_rw [hRic]
  unfold ricciFlowConnectionVariationOrthonormal
  have hsum_sub (f h : Fin n → Real) :
      (∑ d, (f d - h d)) = (∑ d, f d) - (∑ d, h d) :=
    Finset.sum_sub_distrib (s := Finset.univ) f h
  ring_nf
  simp_rw [hsum_sub]
  abel

end DifferentialGeometry.PDE.RicciFlow
