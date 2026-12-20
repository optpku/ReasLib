/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Matrix.Carrier
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Evolution.TimeDerivative
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.TriangularJets

/-! # The Harnack quadratic form and its perturbation -/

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

def hamiltonHarnackQuadraticAt
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (clock : HarnackClock) (x : M)
    (U : HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x) : Real :=
  hamiltonQuadraticAt (S.base.metric clock.time)
    ⟨S.base.rm04 clock.time x,
      DifferentialGeometry.Geometry.Curvature.metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric clock.time) x⟩
    (hamiltonPAt (I := I) (S.base.metric clock.time) x)
    (hamiltonMAt (I := I) clock (S.base.metric clock.time) x) U W

def hamiltonUnshiftedHarnackQuadraticAt
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M)
    (U : HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x) : Real :=
  hamiltonQuadraticAt (S.base.metric t)
    ⟨S.base.rm04 t x,
      metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric t) x⟩
    (hamiltonPAt (I := I) (S.base.metric t) x)
    (hamiltonMbarAt (I := I) (S.base.metric t) x) U W

omit [SigmaCompactSpace M] in
theorem hamiltonHarnackQuadraticAt_eq_unshifted_add
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (clock : HarnackClock) (x : M)
    (U : HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x) :
    hamiltonHarnackQuadraticAt (I := I) S clock x U W =
      hamiltonUnshiftedHarnackQuadraticAt (I := I) S clock.time x U W +
        inner0S (I := I) (S.base.metric clock.time) x 2
            (metricRicci (I := I) (M := M) (S.base.metric clock.time) x)
            (W.product W) / (2 * clock.elapsed) := by
  unfold hamiltonHarnackQuadraticAt hamiltonUnshiftedHarnackQuadraticAt
  unfold hamiltonQuadraticAt hamiltonMAt
  rw [inner0S_add_left, _root_.DifferentialGeometry.Tensor0SBundle.inner0S_smul_left]
  ring

omit [SigmaCompactSpace M] in
theorem hamiltonHarnackQuadraticAt_eq_hamiltonBlockQuadratic
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (clock : HarnackClock) (x : M)
    (U : HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x)
    {A : Type*} [Fintype A] [DecidableEq A]
    (basis : Module.Basis A Real (TangentSpace I x))
    (hinv : MetricInverseInBasis (I := I)
      (S.base.metric clock.time) x basis (identityInvMetric (Idx := A))) :
    hamiltonHarnackQuadraticAt (I := I) S clock x U W =
      hamiltonBlockQuadratic
        (fun a b c d => tensor04StandardAt (I := I) (M := M)
          (S.base.rm04 clock.time x) (basis a) (basis b) (basis d) (basis c))
        (fun a b c => hamiltonPAt (I := I)
          (S.base.metric clock.time) x ![basis a, basis b, basis c])
        (fun a b => hamiltonMAt (I := I) clock
          (S.base.metric clock.time) x ![basis a, basis b])
        (fun a b => U ![basis a, basis b])
        (fun a => W ![basis a]) := by
  unfold hamiltonHarnackQuadraticAt
  exact hamiltonQuadraticAt_eq_hamiltonBlockQuadratic
    (S.base.metric clock.time)
    ⟨S.base.rm04 clock.time x,
      DifferentialGeometry.Geometry.Curvature.metricRm04At_mem_algebraicCurvatureTensorSubmodule
        (I := I) (S.base.metric clock.time) x⟩
    (hamiltonPAt (I := I) (S.base.metric clock.time) x)
    (hamiltonMAt (I := I) clock (S.base.metric clock.time) x)
    U W basis hinv

omit [SigmaCompactSpace M] in
def HamiltonHarnack.hamiltonPerturbedHarnackQuadraticAt
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (clock : HarnackClock) (phi psi : Real) (x : M)
    (U : HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x) : Real :=
  hamiltonHarnackQuadraticAt (I := I) S clock x U W +
    (phi / clock.elapsed) *
      normSq0S (I := I) (S.base.metric clock.time) x 1 W +
    psi * normSq0S (I := I) (S.base.metric clock.time) x 2 U.toTensor0S

omit [SigmaCompactSpace M] in
theorem HamiltonHarnack.hamiltonPerturbedHarnackQuadraticAt_eq_inner
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (clock : HarnackClock) (ht : clock.time ∈ D.regular)
    (phi psi : Real) (x : M)
    (U : HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x) :
    hamiltonPerturbedHarnackQuadraticAt (I := I) S clock phi psi x U W =
      inner0S (I := I) (S.base.metric clock.time) x 4
          ((S.base.rm04 clock.time x).domDomCongr curvatureSlotSwap)
          (U.toTensor0S.product U.toTensor0S) +
        2 * inner0S (I := I) (S.base.metric clock.time) x 3
          (hamiltonPField (I := I) (S.base.metric clock.time) x)
          (U.toTensor0S.product W) +
        inner0S (I := I) (S.base.metric clock.time) x 2
          (hamiltonMOriginField (I := I) clock.origin clock.time (S.base.metric clock.time) x)
          (W.product W) +
        (phi / clock.elapsed) *
          inner0S (I := I) (S.base.metric clock.time) x 1 W W +
        psi * inner0S (I := I) (S.base.metric clock.time) x 2
          U.toTensor0S U.toTensor0S := by
  rw [hamiltonPerturbedHarnackQuadraticAt]
  unfold hamiltonHarnackQuadraticAt hamiltonQuadraticAt curvatureBlock
  rw [hamiltonPField_apply, hamiltonMOriginField_eq_hamiltonMAt S hS clock ht]
  rfl

omit [SigmaCompactSpace M] in
theorem hamiltonHarnackQuadraticAt_smul
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (clock : HarnackClock) (x : M) (c : Real)
    (U : HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x) :
    hamiltonHarnackQuadraticAt (I := I) S clock x (c • U) (c • W) =
      c ^ 2 * hamiltonHarnackQuadraticAt (I := I) S clock x U W := by
  have hUU :
      (c • U).toTensor0S.product (c • U).toTensor0S =
        c ^ 2 • U.toTensor0S.product U.toTensor0S := by
    ext v
    simp only [Tensor0SSpace.product_apply,
      HamiltonHarnackTwoForm.toTensor0S_smul, Tensor0SSpace.smul_apply,
      HamiltonHarnackTwoForm.toTensor0S_apply, smul_eq_mul]
    ring
  have hUW :
      (c • U).toTensor0S.product (c • W) =
        c ^ 2 • U.toTensor0S.product W := by
    ext v
    simp only [Tensor0SSpace.product_apply,
      HamiltonHarnackTwoForm.toTensor0S_smul, Tensor0SSpace.smul_apply,
      HamiltonHarnackTwoForm.toTensor0S_apply, smul_eq_mul]
    ring
  have hWW : (c • W).product (c • W) = c ^ 2 • W.product W := by
    ext v
    simp only [Tensor0SSpace.product_apply, Tensor0SSpace.smul_apply, smul_eq_mul]
    ring
  unfold hamiltonHarnackQuadraticAt hamiltonQuadraticAt curvatureBlock
  rw [hUU, hUW, hWW]
  simp only [DifferentialGeometry.Tensor0SBundle.inner0S_smul_right]
  ring

omit [SigmaCompactSpace M] in
theorem HamiltonHarnack.hamiltonPerturbedHarnackQuadraticAt_smul
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (clock : HarnackClock) (phi psi : Real) (x : M) (c : Real)
    (U : HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x) :
    hamiltonPerturbedHarnackQuadraticAt (I := I) S clock phi psi x
        (c • U) (c • W) =
      c ^ 2 * hamiltonPerturbedHarnackQuadraticAt
        (I := I) S clock phi psi x U W := by
  unfold hamiltonPerturbedHarnackQuadraticAt
  rw [hamiltonHarnackQuadraticAt_smul]
  rw [HamiltonHarnackTwoForm.toTensor0S_smul]
  rw [Tensor0SBundle.normSq0S_smul, Tensor0SBundle.normSq0S_smul]
  ring

omit [CompleteSpace E] [SigmaCompactSpace M] in
def normalizeHarnackCarrier
    (gRef : SmoothRiemannianMetric I M) (x : M)
    (z : HarnackCarrierFiber (E := E) (I := I) (M := M) x) :
    HarnackCarrierFiber (E := E) (I := I) (M := M) x := by
  classical
  exact if z = 0 then z else
    (Real.sqrt (harnackCarrierNormSq (E := E) (I := I) (M := M) gRef
      (Bundle.TotalSpace.mk' (HarnackCarrierModel (E := E)) x z)))⁻¹ • z

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem normalizeHarnackCarrier_ne_zero
    (gRef : SmoothRiemannianMetric I M) (x : M)
    (z : HarnackCarrierFiber (E := E) (I := I) (M := M) x)
    (hz : z ≠ 0) :
    normalizeHarnackCarrier (E := E) (I := I) (M := M) gRef x z ≠ 0 := by
  rw [normalizeHarnackCarrier, ite_eq_right hz]
  have hq := harnackCarrierNormSq_pos (E := E) (I := I) (M := M) gRef
    (Bundle.TotalSpace.mk' (HarnackCarrierModel (E := E)) x z) hz
  exact smul_ne_zero (inv_ne_zero (ne_of_gt (Real.sqrt_pos.2 hq))) hz

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem normalizeHarnackCarrier_normSq
    (gRef : SmoothRiemannianMetric I M) (x : M)
    (z : HarnackCarrierFiber (E := E) (I := I) (M := M) x)
    (hz : z ≠ 0) :
    harnackCarrierNormSq (E := E) (I := I) (M := M) gRef
        (Bundle.TotalSpace.mk' (HarnackCarrierModel (E := E)) x
          (normalizeHarnackCarrier (E := E) (I := I) (M := M) gRef x z)) = 1 := by
  let q := harnackCarrierNormSq (E := E) (I := I) (M := M) gRef
    (Bundle.TotalSpace.mk' (HarnackCarrierModel (E := E)) x z)
  have hq : 0 < q :=
    harnackCarrierNormSq_pos (E := E) (I := I) (M := M) gRef
      (Bundle.TotalSpace.mk' (HarnackCarrierModel (E := E)) x z) hz
  have hsqrt : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  rw [normalizeHarnackCarrier, ite_eq_right hz]
  rw [harnackCarrierNormSq_smul]
  change (Real.sqrt q)⁻¹ ^ 2 * q = 1
  field_simp [ne_of_gt hsqrt]
  exact (Real.sq_sqrt hq.le).symm

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
def HamiltonHarnack.hamiltonPerturbedHarnackQuadraticValue
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (origin : Real) (phi : Real -> M -> Real) (psi : Real -> Real)
    (t : Real) (x : M)
    (z : HarnackCarrierFiber (E := E) (I := I) (M := M) x) : Real := by
  classical
  exact if ht : origin < t then
    if z = 0 then 1 else
      hamiltonPerturbedHarnackQuadraticAt (I := I) S ⟨origin, t, ht⟩
        (phi t x) (psi t) x z.1 z.2
  else 1

omit [SigmaCompactSpace M] in
theorem HamiltonHarnack.hamiltonPerturbedHarnackQuadraticValue_zero
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (origin : Real) (phi : Real -> M -> Real) (psi : Real -> Real)
    (t : Real) (x : M) :
    hamiltonPerturbedHarnackQuadraticValue
      (E := E) (I := I) (M := M) S origin phi psi t x 0 = 1 := by
  classical
  simp [hamiltonPerturbedHarnackQuadraticValue]

omit [SigmaCompactSpace M] in
theorem HamiltonHarnack.hamiltonPerturbedHarnackQuadraticValue_of_ne_zero
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (origin : Real) (phi : Real -> M -> Real) (psi : Real -> Real)
    (t : Real) (ht : origin < t) (x : M)
    (z : HarnackCarrierFiber (E := E) (I := I) (M := M) x)
    (hz : z ≠ 0) :
    hamiltonPerturbedHarnackQuadraticValue
        (E := E) (I := I) (M := M) S origin phi psi t x z =
      hamiltonPerturbedHarnackQuadraticAt (I := I) S ⟨origin, t, ht⟩
        (phi t x) (psi t) x z.1 z.2 := by
  classical
  simp only [hamiltonPerturbedHarnackQuadraticValue, dite_eq_left ht, ite_eq_right hz]

omit [SigmaCompactSpace M] in
theorem HamiltonHarnack.hamiltonPerturbedHarnackQuadraticAt_eq_block
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (clock : HarnackClock) (phi psi : Real) (x : M)
    (U : HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x)
    {A : Type*} [Fintype A] [DecidableEq A]
    (basis : Module.Basis A Real (TangentSpace I x))
    (hinv : MetricInverseInBasis (I := I)
      (S.base.metric clock.time) x basis (identityInvMetric (Idx := A))) :
    hamiltonPerturbedHarnackQuadraticAt (I := I) S clock phi psi x U W =
      hamiltonBlockQuadratic
        (hamiltonPerturbedCurvatureBlock
          (fun a b c d => tensor04StandardAt (I := I) (M := M)
            (S.base.rm04 clock.time x) (basis a) (basis b) (basis d) (basis c))
          psi)
        (fun a b c => hamiltonPAt (I := I)
          (S.base.metric clock.time) x ![basis a, basis b, basis c])
        (hamiltonPerturbedMBlock clock
          (fun a b => hamiltonMAt (I := I) clock
            (S.base.metric clock.time) x ![basis a, basis b])
          phi)
        (fun a b => U ![basis a, basis b])
        (fun a => W ![basis a]) := by
  classical
  have hWnorm :
      normSq0S (I := I) (S.base.metric clock.time) x 1 W =
        ∑ a : A, (W ![basis a]) ^ 2 := by
    exact Tensor0SBundle.normSq0S_one_identity_eq_sum
      (I := I) (S.base.metric clock.time) x basis hinv W
  have hUnorm :
      normSq0S (I := I) (S.base.metric clock.time) x 2 U.toTensor0S =
        ∑ a : A, ∑ b : A, (U ![basis a, basis b]) ^ 2 := by
    exact Tensor0SBundle.normSq0S_two_identity_eq_sum
      (I := I) (S.base.metric clock.time) x basis hinv U.toTensor0S
  have hUskew : ∀ a b : A,
      U ![basis a, basis b] = -U ![basis b, basis a] := by
    intro a b
    calc
      U ![basis a, basis b] = U (fun i => basis (![a, b] i)) := by
        exact congrArg U (by funext i; fin_cases i <;> rfl)
      _ = -U (fun i => basis (![b, a] i)) := by
        simpa only [HamiltonHarnackTwoForm.component, component0S_apply,
          HamiltonHarnackTwoForm.toTensor0S_apply] using
            HamiltonHarnackTwoForm.component_skew (I := I) basis U a b
      _ = -U ![basis b, basis a] := by
        congr 1
        exact congrArg U (by funext i; fin_cases i <;> rfl)
  rw [hamiltonPerturbedBlockQuadratic_expand (hU := hUskew)]
  rw [← hamiltonHarnackQuadraticAt_eq_hamiltonBlockQuadratic
    (I := I) S clock x U W basis hinv]
  rw [← hWnorm, ← hUnorm]
  rfl

namespace HamiltonHarnack

variable {D : RealTimeInterval} {n : ℕ} {x : M}

/-- The same contraction is used in the evolving metric and in a fixed
Uhlenbeck frame. The first coefficient already includes the curvature slot swap. -/
def tensorQuadratic (g : SmoothRiemannianMetric I M)
    (K : Tensor0SSpace 4 I x) (P : Tensor0SSpace 3 I x)
    (B U : Tensor0SSpace 2 I x) (W : Tensor0SSpace 1 I x) : Real :=
  inner0S g x 4 K (U.product U) + 2 * inner0S g x 3 P (U.product W) +
    inner0S g x 2 B (W.product W)

variable (S : SolutionOn (I := I) (M := M) D) (clock : HarnackClock)

section Evaluation

variable (U : Real → Tensor0SField (I := I) (M := M) ∞ 2)
variable (W : Real → Tensor0SField (I := I) (M := M) ∞ 1)

/-- Hamilton's polynomial evaluated on moving test tensors. -/
def testQuadratic (r : Real) (y : M) : Real :=
  let g := S.base.metric r
  tensorQuadratic g (hamiltonKField S r y) (hamiltonPField g y)
    (hamiltonMOriginField clock.origin r g y) (U r y) (W r y)

def perturbedTestQuadratic (phi : Real → M → Real) (psi : Real → Real)
    (r : Real) (y : M) : Real :=
  testQuadratic S clock U W r y +
    (phi r y / (r - clock.origin)) * normSq0S (S.base.metric r) y 1 (W r y) +
    psi r * normSq0S (S.base.metric r) y 2 (U r y)

end Evaluation

section Reaction

variable (frame : Fin n → TangentSpace I x)
variable (U : Fin n → Fin n → Real) (W : Fin n → Real)

/-- The zeroth order part of the test scalar heat equation. Using a frame
as a function also admits a basis transported by an isometry. -/
def blockReaction : Real :=
  let K := fun i j k l => S.base.rm04 clock.time x
    (vec4 (frame i) (frame j) (frame l) (frame k))
  let P := fun i j k => hamiltonPField (S.base.metric clock.time) x
    (vec3 (frame i) (frame j) (frame k))
  let B := fun i j => hamiltonMOriginField clock.origin clock.time
    (S.base.metric clock.time) x (vec2 (frame i) (frame j))
  hamiltonBlockJ K P B U W + hamiltonBlockSigmaSquare K P U W

/-- Reaction including the scalar heat of the first weight, the time
derivative of the second weight and the squared gradient of the two-form. -/
def perturbedBlockReaction (phi psi heatPhi dPsi : Real) : Real :=
  let Ric := fun i j => metricRicci (S.base.metric clock.time) x (vec2 (frame i) (frame j))
  blockReaction S clock frame U W +
    (heatPhi / clock.elapsed + phi / clock.elapsed ^ 2) * (∑ i, (W i) ^ 2) +
    dPsi * (∑ i, ∑ j, (U i j) ^ 2) -
    2 * psi * (∑ e, ∑ i, ∑ j,
      (hamiltonTestJetDU clock Ric (fun p q => if p = q then 1 else 0) W e i j) ^ 2)

end Reaction
end HamiltonHarnack

end DifferentialGeometry.PDE.RicciFlow
