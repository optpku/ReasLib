/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Operator.CovariantTensor.Contractions
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.MEvolution
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.MIdentities

/-!
# Tensor fields in Hamilton's matrix Harnack estimate

The Levi-Civita derivative acts on the underlying fields. The only
permutations specified by hand are the undifferentiated contractions.
The derivative rules insert the new slot and apply the product rule.
-/

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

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

def HamiltonHarnack.metricNabla3RicField
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) ∞ 5 :=
  metricNabla0S g (metricNabla2Ric g)

open HamiltonHarnack

def hamiltonNablaPField
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) ∞ 4 :=
  metricNabla0S g (hamiltonPField g)

def HamiltonHarnack.hamiltonNabla2PField
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) ∞ 5 :=
  metricNabla0S g (hamiltonNablaPField g)

def hamiltonNabla3PField
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) ∞ 6 :=
  metricNabla0S g (hamiltonNabla2PField g)

def HamiltonHarnack.vec6 {x : M} (A B C D E F : TangentSpace I x) : Fin 6 → TangentSpace I x :=
  fun i => if i = 0 then A else if i = 1 then B else if i = 2 then C else
    if i = 3 then D else if i = 4 then E else F

private theorem hamiltonNablaPField_eq [T2Space M] (g : SmoothRiemannianMetric I M) :
    hamiltonNablaPField g =
      metricNabla2Ric g - Tensor0SField.domDomCongr ∞ (Equiv.swap (1 : Fin 4) 2)
        (metricNabla2Ric g) := by
  have h : frontExtendEquiv (Equiv.swap (0 : Fin 3) 1) = Equiv.swap (1 : Fin 4) 2 := by
    ext i
    fin_cases i <;> rfl
  rw [hamiltonNablaPField, hamiltonPField, metricNabla0S_sub,
    metricNabla0S_domDomCongr, h]
  rfl

theorem hamiltonNablaPField_apply
    [T2Space M]
    (g : SmoothRiemannianMetric I M) (x : M)
    (A B C D : TangentSpace I x) :
    hamiltonNablaPField g x (vec4 A B C D) =
      metricNabla2Ric g x (vec4 A B C D) -
        metricNabla2Ric g x (vec4 A C B D) := by
  rw [hamiltonNablaPField_eq]
  simp only [ContMDiffSection.coe_sub, Pi.sub_apply, Tensor0SSpace.sub_apply,
    Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
  congr 2
  funext q
  fin_cases q <;> rfl

/-- For a finite list of slots only injectivity must be checked. -/
private def slotPermutation {n : ℕ} (e : Fin n → Fin n) (h : Function.Injective e) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective e (Finite.injective_iff_bijective.mp h)

private def hamiltonRicciSquareFieldPerm : Equiv.Perm (Fin 4) :=
  slotPermutation ![2, 0, 1, 3] (by decide)

private def hamiltonCurvatureRicciFieldPerm : Equiv.Perm (Fin 6) :=
  slotPermutation ![4, 0, 2, 5, 1, 3] (by decide)

def HamiltonHarnack.hamiltonRicciSquareField
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) ∞ 2 :=
  metricTraceFirstTwoField g
    (Tensor0SField.domDomCongr ∞ hamiltonRicciSquareFieldPerm
      (tensor0SFieldProduct ∞
        (metricRicci g)
        (metricRicci g)))

def hamiltonCurvatureRicciField
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) ∞ 2 :=
  metricDoubleTrace g hamiltonCurvatureRicciFieldPerm
    (tensor0SFieldProduct (s := 4) (q := 2) ∞ (metricRm04 g) (metricRicci g))

def HamiltonHarnack.metricRicciTimeDerivativeField
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) ∞ 2 :=
  metricTraceFirstTwoField g
      (metricNabla2Ric g) +
    (2 : Real) • hamiltonCurvatureRicciField g +
    (-2 : Real) • hamiltonRicciSquareField g

def HamiltonHarnack.metricNablaRicciTimeDerivativeField
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) ∞ 3 :=
  metricNabla0S g (metricRicciTimeDerivativeField g)

def HamiltonHarnack.metricNablaRm04Field
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) ∞ 5 :=
  metricNabla0S g (metricRm04 g)

def HamiltonHarnack.metricNablaRoughRicciField
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) ∞ 3 :=
  metricTraceFirstTwoField g
    (Tensor0SField.domDomCongr ∞
      (traceNablaShuffle 2) (metricNabla3RicField g))

def HamiltonHarnack.hamiltonNablaRicciSquareField
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) ∞ 3 :=
  metricNabla0S g (hamiltonRicciSquareField g)

def HamiltonHarnack.hamiltonNablaCurvatureRicciField
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) ∞ 3 :=
  metricNabla0S g (hamiltonCurvatureRicciField g)

def HamiltonHarnack.metricNablaRicciTimeDerivativeExpandedField
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) ∞ 3 :=
  metricNablaRoughRicciField g +
    (2 : Real) • hamiltonNablaCurvatureRicciField g +
    (-2 : Real) • hamiltonNablaRicciSquareField g

private def ricciFlowConnectionVariationFieldPerm : Equiv.Perm (Fin 3) :=
  slotPermutation ![2, 0, 1] (by decide)

def HamiltonHarnack.ricciFlowConnectionVariationField
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) ∞ 3 :=
  (-1 : Real) • metricNablaRic g +
    (-1 : Real) • Tensor0SField.domDomCongr ∞
      (Equiv.swap (0 : Fin 3) 1) (metricNablaRic g) +
    Tensor0SField.domDomCongr ∞
      ricciFlowConnectionVariationFieldPerm
      (metricNablaRic g)

private def connectionVariationRicciFirstFieldPerm : Equiv.Perm (Fin 5) :=
  slotPermutation ![2, 4, 0, 1, 3] (by decide)

private def connectionVariationRicciSecondFieldPerm : Equiv.Perm (Fin 5) :=
  slotPermutation ![3, 4, 0, 1, 2] (by decide)

def HamiltonHarnack.connectionVariationRicciFirstField
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) ∞ 3 :=
  metricTraceFirstTwoField g
    (Tensor0SField.domDomCongr ∞
      connectionVariationRicciFirstFieldPerm
      (tensor0SFieldProduct ∞
        (ricciFlowConnectionVariationField g)
        (metricRicci g)))

def HamiltonHarnack.connectionVariationRicciSecondField
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) ∞ 3 :=
  metricTraceFirstTwoField g
    (Tensor0SField.domDomCongr ∞
      connectionVariationRicciSecondFieldPerm
      (tensor0SFieldProduct ∞
        (ricciFlowConnectionVariationField g)
        (metricRicci g)))

def HamiltonHarnack.hamiltonPTimeDerivativeField
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) ∞ 3 :=
  metricNablaRicciTimeDerivativeField g -
    Tensor0SField.domDomCongr ∞
      (Equiv.swap (0 : Fin 3) 1)
      (metricNablaRicciTimeDerivativeField g) -
    connectionVariationRicciFirstField g +
    connectionVariationRicciSecondField g

def hamiltonNablaPTimeDerivativeField
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) ∞ 4 :=
  metricNabla0S g (hamiltonPTimeDerivativeField g)

theorem hamiltonNablaPField_realizes
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    TotalNabla0SRealizes (I := I) (M := M) 3 (metricCov g)
      (hamiltonPField g) (hamiltonNablaPField g) := by
  exact metricNabla0S_realizes g _

def HamiltonHarnack.metricNabla2Rm04Field
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) ∞ 6 :=
  metricNabla0S g (metricNablaRm04Field g)

def HamiltonHarnack.hamiltonNabla2CurvatureRicciField
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) ∞ 4 :=
  metricNabla0S g (hamiltonNablaCurvatureRicciField g)

def hamiltonCurvatureRicciRoughLaplacianField
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) ∞ 2 :=
  metricTraceFirstTwoField g
    (hamiltonNabla2CurvatureRicciField g)

private def ricciPFirstFieldPerm : Equiv.Perm (Fin 5) :=
  slotPermutation ![2, 0, 1, 3, 4] (by decide)

private def ricciPSecondFieldPerm : Equiv.Perm (Fin 5) :=
  slotPermutation ![3, 0, 2, 1, 4] (by decide)

private def ricciPThirdFieldPerm : Equiv.Perm (Fin 5) :=
  slotPermutation ![4, 0, 2, 3, 1] (by decide)

def HamiltonHarnack.ricciPContractionField
    [T2Space M]
    (g : SmoothRiemannianMetric I M) (perm : Equiv.Perm (Fin 5)) :
    Tensor0SField (I := I) (M := M) ∞ 3 :=
  metricTraceFirstTwoField g
    (Tensor0SField.domDomCongr ∞ perm
      (tensor0SFieldProduct ∞
        (metricRicci g)
        (hamiltonPField g)))

def HamiltonHarnack.ricciPActionField
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) ∞ 3 :=
  ricciPContractionField g ricciPFirstFieldPerm +
    ricciPContractionField g ricciPSecondFieldPerm +
    ricciPContractionField g ricciPThirdFieldPerm

def HamiltonHarnack.hamiltonPRoughLaplacianField
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) ∞ 3 :=
  metricTraceFirstTwoField g
    (hamiltonNabla2PField g)

def hamiltonDivPRoughLaplacianField
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) ∞ 2 :=
  metricTraceFirstTwoField g
    (metricTraceFirstTwoField g
      (hamiltonNabla3PField g))

def hamiltonDivPField
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) ∞ 2 :=
  metricTraceFirstTwoField g
    (hamiltonNablaPField g)

def hamiltonMOriginField
    [T2Space M]
    (origin time : Real) (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) ∞ 2 :=
  hamiltonDivPField g + hamiltonCurvatureRicciField g +
    (1 / (2 * (time - origin)) : Real) •
      metricRicci g

def HamiltonHarnack.hamiltonNabla2PExpectedField
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) ∞ 5 :=
  metricNabla3RicField g -
    Tensor0SField.domDomCongr ∞
      (frontExtendEquiv (Equiv.swap (1 : Fin 4) 2))
      (metricNabla3RicField g)

theorem HamiltonHarnack.hamiltonNabla2PField_eq_expected
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    hamiltonNabla2PField g =
      hamiltonNabla2PExpectedField g := by
  rw [hamiltonNabla2PField, hamiltonNablaPField_eq, metricNabla0S_sub,
    metricNabla0S_domDomCongr]
  rfl

def HamiltonHarnack.hamiltonPHeatField
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) ∞ 3 :=
  hamiltonPTimeDerivativeField g + ricciPActionField g -
    hamiltonPRoughLaplacianField g

private def curvaturePFirstFieldPerm : Equiv.Perm (Fin 7) :=
  slotPermutation ![4, 0, 2, 5, 1, 3, 6] (by decide)

private def curvaturePSecondFieldPerm : Equiv.Perm (Fin 7) :=
  slotPermutation ![4, 0, 2, 6, 1, 5, 3] (by decide)

private def curvaturePThirdFieldPerm : Equiv.Perm (Fin 7) :=
  slotPermutation ![5, 0, 2, 6, 4, 1, 3] (by decide)

private def ricciNablaRmFieldPerm : Equiv.Perm (Fin 7) :=
  slotPermutation ![0, 2, 1, 4, 5, 3, 6] (by decide)

def HamiltonHarnack.hamiltonPEvolutionReactionField
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    Tensor0SField (I := I) (M := M) ∞ 3 :=
  (2 : Real) • metricDoubleTrace g curvaturePFirstFieldPerm
      (tensor0SFieldProduct (s := 4) (q := 3) ∞ (metricRm04 g) (hamiltonPField g)) +
    (2 : Real) • metricDoubleTrace g curvaturePSecondFieldPerm
      (tensor0SFieldProduct (s := 4) (q := 3) ∞ (metricRm04 g) (hamiltonPField g)) +
    (2 : Real) • metricDoubleTrace g curvaturePThirdFieldPerm
      (tensor0SFieldProduct (s := 4) (q := 3) ∞ (metricRm04 g) (hamiltonPField g)) -
    (2 : Real) • metricDoubleTrace g ricciNablaRmFieldPerm
      (tensor0SFieldProduct (s := 2) (q := 5) ∞ (metricRicci g) (metricNablaRm04Field g))

theorem HamiltonHarnack.metricNablaRicciTimeDerivativeExpandedField_eq
    [T2Space M]
    (g : SmoothRiemannianMetric I M) :
    metricNablaRicciTimeDerivativeExpandedField g =
      metricNablaRicciTimeDerivativeField g := by
  rw [metricNablaRicciTimeDerivativeField, metricRicciTimeDerivativeField,
    metricNabla0S_add, metricNabla0S_add, metricNabla0S_smul, metricNabla0S_smul,
    metricNabla0S_trace]
  rfl

theorem HamiltonHarnack.hamiltonRicciSquareField_apply_basis
    [T2Space M]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx → Idx → Real)
    (hinv : MetricInverseInBasis g x basis gInv)
    (A B : TangentSpace I x) :
    hamiltonRicciSquareField g x (vec2 A B) =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j *
          (metricRicci g x (vec2 A (basis i)) *
            metricRicci g x (vec2 (basis j) B)) := by
  classical
  rw [hamiltonRicciSquareField, metricTraceFirstTwoField_apply,
    metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis g basis gInv hinv]
  unfold metricTrace0S2InBasis
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply,
    tensor0SField_product_apply]
  congr 2 <;> funext k <;> fin_cases k <;> rfl

theorem HamiltonHarnack.hamiltonCurvatureRicciField_apply_basis
    [T2Space M]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx → Idx → Real)
    (hinv : MetricInverseInBasis g x basis gInv)
    (A B : TangentSpace I x) :
    hamiltonCurvatureRicciField g x (vec2 A B) =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j *
          (∑ k : Idx, ∑ l : Idx,
            gInv k l *
              (metricRm04 g x
                  (vec4 A (basis k) (basis i) B) *
                metricRicci g x
                  (vec2 (basis l) (basis j)))) := by
  classical
  rw [hamiltonCurvatureRicciField, metricDoubleTrace, metricTraceFirstTwoField_apply,
    metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis g basis gInv hinv]
  unfold metricTrace0S2InBasis
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis g basis gInv hinv]
  unfold metricTrace0S2InBasis
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  rw [Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply,
    tensor0SField_product_apply]
  congr 2 <;> funext k <;> fin_cases k <;> rfl

theorem HamiltonHarnack.connectionVariationRicciFirstField_apply_basis
    [T2Space M]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx → Idx → Real)
    (hinv : MetricInverseInBasis g x basis gInv)
    (A B C : TangentSpace I x) :
    connectionVariationRicciFirstField g x
        (vec3 A B C) =
      ∑ p : Idx, ∑ q : Idx,
        gInv p q *
          (ricciFlowConnectionVariationField g x
              (vec3 A C (basis p)) *
            metricRicci g x
              (vec2 (basis q) B)) := by
  classical
  rw [connectionVariationRicciFirstField, metricTraceFirstTwoField_apply,
    metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis g basis gInv hinv]
  unfold metricTrace0S2InBasis
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  rw [Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply,
    tensor0SField_product_apply]
  congr 2 <;> funext k <;> fin_cases k <;> rfl

theorem HamiltonHarnack.connectionVariationRicciSecondField_apply_basis
    [T2Space M]
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M) {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx → Idx → Real)
    (hinv : MetricInverseInBasis g x basis gInv)
    (A B C : TangentSpace I x) :
    connectionVariationRicciSecondField g x
        (vec3 A B C) =
      ∑ p : Idx, ∑ q : Idx,
        gInv p q *
          (ricciFlowConnectionVariationField g x
              (vec3 B C (basis p)) *
            metricRicci g x
              (vec2 (basis q) A)) := by
  classical
  rw [connectionVariationRicciSecondField, metricTraceFirstTwoField_apply,
    metricTraceFirstTwo0STensor_apply,
    metricTraceFirstTwo0SAt_eq_sum_basis g basis gInv hinv]
  unfold metricTrace0S2InBasis
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Finset.sum_congr rfl fun q _ => ?_
  congr 1
  rw [Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply,
    tensor0SField_product_apply]
  congr 2 <;> funext k <;> fin_cases k <;> rfl

theorem HamiltonHarnack.ricciFlowConnectionVariationField_apply
    [T2Space M]
    (g : SmoothRiemannianMetric I M) (x : M)
    (A B C : TangentSpace I x) :
    ricciFlowConnectionVariationField g x
        (vec3 A B C) =
      -metricNablaRic g x (vec3 A B C) -
        metricNablaRic g x (vec3 B A C) +
        metricNablaRic g x (vec3 C A B) := by
  rw [ricciFlowConnectionVariationField]
  simp only [ContMDiffSection.coe_add, Pi.add_apply,
    ContMDiffSection.coe_smul, Pi.smul_apply, Tensor0SSpace.add_apply,
    Tensor0SSpace.smul_apply, smul_eq_mul, neg_one_mul,
    Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply]
  have hswap :
      (fun q => vec3 A B C ((Equiv.swap (0 : Fin 3) 1) q)) =
        vec3 B A C := by
    funext q
    fin_cases q <;> rfl
  have hperm :
      (fun q => vec3 A B C (ricciFlowConnectionVariationFieldPerm q)) =
        vec3 C A B := by
    funext q
    fin_cases q <;> rfl
  rw [hswap, hperm]
  ring

end DifferentialGeometry.PDE.RicciFlow
