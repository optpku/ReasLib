/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Matrix.InnerProduct
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Matrix.Quadratic
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Evolution.ShiBounds

/-! # Positivity of the reaction on null vectors -/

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

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem hamiltonTensor0SOfSkewComponents_skew
    {A : Type*} [Fintype A] {x : M}
    (basis : Module.Basis A Real (TangentSpace I x))
    (c : A -> A -> Real) :
    let U := (coordEquiv0S (I := I) basis _).symm
      (fun slots : Fin 2 -> A =>
        (c (slots 0) (slots 1) - c (slots 1) (slots 0)) / 2)
    forall X Y : TangentSpace I x, U ![X, Y] = -U ![Y, X] := by
  dsimp only
  let U := (coordEquiv0S (I := I) basis _).symm
    (fun slots : Fin 2 -> A =>
      (c (slots 0) (slots 1) - c (slots 1) (slots 0)) / 2)
  have htensor : U.domDomCongr (Equiv.swap (0 : Fin 2) 1) = -U := by
    apply (tensor0SBasis (I := I) basis 2).repr.injective
    ext slots
    rw [tensor0SBasis_repr, tensor0SBasis_repr]
    rw [component0S_apply]
    change U ((fun i => basis (slots i)) ∘ (Equiv.swap (0 : Fin 2) 1)) =
      (-U) (fun i => basis (slots i))
    have hswap : ((fun i => basis (slots i)) ∘ (Equiv.swap (0 : Fin 2) 1)) =
        fun i => basis (![slots 1, slots 0] i) := by
      funext i
      fin_cases i <;> rfl
    rw [hswap, coordEquiv0S_symm_apply]
    change _ = -U (fun i => basis (slots i))
    rw [coordEquiv0S_symm_apply]
    simp
    ring
  intro X Y
  have h := congrArg (fun T : Tensor0SSpace 2 I x => T ![Y, X]) htensor
  have hswapXY : ![Y, X] ∘ (Equiv.swap (0 : Fin 2) 1) = ![X, Y] := by
    funext i
    fin_cases i <;> rfl
  change U (![Y, X] ∘ (Equiv.swap (0 : Fin 2) 1)) = (-U) ![Y, X] at h
  rw [hswapXY] at h
  simpa using h

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private def hamiltonTwoFormOfComponents
    {A : Type*} [Fintype A] {x : M}
    (basis : Module.Basis A Real (TangentSpace I x))
    (c : A -> A -> Real) : HamiltonHarnackTwoForm (TangentSpace I x) :=
  HamiltonHarnackTwoForm.ofTensor0S (I := I)
    ((coordEquiv0S (I := I) basis _).symm
      (fun slots : Fin 2 -> A =>
        (c (slots 0) (slots 1) - c (slots 1) (slots 0)) / 2))
    (hamiltonTensor0SOfSkewComponents_skew (I := I) basis c)

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem hamiltonTwoFormOfComponents_apply
    {A : Type*} [Fintype A] {x : M}
    (basis : Module.Basis A Real (TangentSpace I x))
    (c : A -> A -> Real) (a b : A) :
    hamiltonTwoFormOfComponents (I := I) basis c ![basis a, basis b] =
      (c a b - c b a) / 2 := by
  change (hamiltonTwoFormOfComponents (I := I) basis c).toTensor0S
      ![basis a, basis b] = _
  rw [hamiltonTwoFormOfComponents,
    HamiltonHarnackTwoForm.toTensor0S_ofTensor0S]
  rw [show ![basis a, basis b] = fun i => basis (![a, b] i) by
    funext i
    fin_cases i <;> rfl, coordEquiv0S_symm_apply]
  rfl

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem hamiltonTensor0SOfCovectorComponents_apply
    {A : Type*} [Fintype A] {x : M}
    (basis : Module.Basis A Real (TangentSpace I x))
    (c : A -> Real) (a : A) :
    (coordEquiv0S (I := I) basis _).symm
        (fun slots : Fin 1 -> A => c (slots 0)) ![basis a] = c a := by
  rw [show ![basis a] = fun i => basis (![a] i) by
    funext i
    fin_cases i
    rfl, coordEquiv0S_symm_apply]
  rfl

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem hamilton_sum_mul_skew_projection
    {A : Type*} [Fintype A]
    (F U : A -> A -> Real)
    (hF : forall a b, F a b = -F b a) :
    (∑ a, ∑ b, F a b * U a b) =
      ∑ a, ∑ b, F a b * ((U a b - U b a) / 2) := by
  classical
  have hswap : (∑ a, ∑ b, F a b * U b a) =
      -(∑ a, ∑ b, F a b * U a b) := by
    calc
      (∑ a, ∑ b, F a b * U b a) =
          ∑ b, ∑ a, F a b * U b a := by rw [Finset.sum_comm]
      _ = ∑ a, ∑ b, F b a * U a b := rfl
      _ = -(∑ a, ∑ b, F a b * U a b) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro a _
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro b _
        rw [hF b a]
        ring
  have hterm (a b : A) :
      F a b * ((U a b - U b a) / 2) =
        (F a b * U a b - F a b * U b a) / 2 := by
    ring
  rw [show (∑ a, ∑ b, F a b * ((U a b - U b a) / 2)) =
      ((∑ a, ∑ b, F a b * U a b) -
        (∑ a, ∑ b, F a b * U b a)) / 2 by
    simp_rw [hterm, sub_div, Finset.sum_sub_distrib, ← Finset.sum_div]]
  rw [hswap]
  ring

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private def hamiltonSkewProjection
    {A : Type*} (U : A -> A -> Real) : A -> A -> Real :=
  fun a b => (U a b - U b a) / 2

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem hamilton_sum_swap_four
    {A : Type*} [Fintype A]
    (F : A -> A -> A -> A -> Real) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) =
      ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  calc
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d) =
        ∑ b, ∑ a, ∑ c, ∑ d, F a b c d := by rw [Finset.sum_comm]
    _ = ∑ b, ∑ c, ∑ a, ∑ d, F a b c d := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]
    _ = ∑ b, ∑ c, ∑ d, ∑ a, F a b c d := by
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_comm]
    _ = ∑ c, ∑ b, ∑ d, ∑ a, F a b c d := by rw [Finset.sum_comm]
    _ = ∑ c, ∑ d, ∑ b, ∑ a, F a b c d := by
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_comm]
    _ = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_comm]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem hamilton_sum_four_mul_skew_projection_first
    {A : Type*} [Fintype A]
    (F : A -> A -> A -> A -> Real)
    (U V : A -> A -> Real)
    (hF : forall a b c d, F a b c d = -F b a c d) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d * U a b * V c d) =
      ∑ a, ∑ b, ∑ c, ∑ d,
        F a b c d * hamiltonSkewProjection U a b * V c d := by
  classical
  have hcoeff : forall a b,
      (∑ c, ∑ d, F a b c d * V c d) =
        -(∑ c, ∑ d, F b a c d * V c d) := by
    intro a b
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro c _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro d _
    rw [hF a b c d]
    ring
  have h := hamilton_sum_mul_skew_projection
    (fun a b => ∑ c, ∑ d, F a b c d * V c d) U hcoeff
  calc
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d * U a b * V c d) =
        ∑ a, ∑ b, (∑ c, ∑ d, F a b c d * V c d) * U a b := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ = ∑ a, ∑ b,
        (∑ c, ∑ d, F a b c d * V c d) * hamiltonSkewProjection U a b := h
    _ = ∑ a, ∑ b, ∑ c, ∑ d,
        F a b c d * hamiltonSkewProjection U a b * V c d := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      ring

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem hamilton_sum_four_mul_skew_projection_second
    {A : Type*} [Fintype A]
    (F : A -> A -> A -> A -> Real)
    (U V : A -> A -> Real)
    (hF : forall a b c d, F a b c d = -F a b d c) :
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d * U a b * V c d) =
      ∑ a, ∑ b, ∑ c, ∑ d,
        F a b c d * U a b * hamiltonSkewProjection V c d := by
  calc
    (∑ a, ∑ b, ∑ c, ∑ d, F a b c d * U a b * V c d) =
        ∑ c, ∑ d, ∑ a, ∑ b, F a b c d * U a b * V c d :=
      hamilton_sum_swap_four _
    _ = ∑ c, ∑ d, ∑ a, ∑ b,
        F a b c d * U a b * hamiltonSkewProjection V c d := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        hamilton_sum_four_mul_skew_projection_first
          (fun c d a b => F a b c d) V U (fun c d a b => hF a b c d)
    _ = ∑ a, ∑ b, ∑ c, ∑ d,
        F a b c d * U a b * hamiltonSkewProjection V c d :=
      (hamilton_sum_swap_four _).symm

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem hamiltonBlockQuadratic_skew_projection
    {A : Type*} [Fintype A]
    (K : A -> A -> A -> A -> Real)
    (P : A -> A -> A -> Real)
    (M : A -> A -> Real)
    (U : A -> A -> Real) (W : A -> Real)
    (hKFirst : forall a b c d, K a b c d = -K b a c d)
    (hKLast : forall a b c d, K a b c d = -K a b d c)
    (hP : forall a b c, P a b c = -P b a c) :
    hamiltonBlockQuadratic K P M U W =
      hamiltonBlockQuadratic K P M (hamiltonSkewProjection U) W := by
  rw [hamiltonBlockQuadratic_eq_hamiltonQuadraticForm,
    hamiltonBlockQuadratic_eq_hamiltonQuadraticForm]
  unfold DifferentialGeometry.Analysis.Spectral.hamiltonQuadraticForm
  have hK1 := hamilton_sum_four_mul_skew_projection_first K U U hKFirst
  have hK2 := hamilton_sum_four_mul_skew_projection_second
    K (hamiltonSkewProjection U) U hKLast
  have hPcoeff : forall a b,
      (∑ c, P a b c * W c) = -(∑ c, P b a c * W c) := by
    intro a b
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro c _
    rw [hP a b c]
    ring
  have hPsum := hamilton_sum_mul_skew_projection
    (fun a b => ∑ c, P a b c * W c) U hPcoeff
  have hPterm :
      (∑ a, ∑ b, ∑ c, P a b c * U a b * W c) =
        ∑ a, ∑ b, ∑ c,
          P a b c * hamiltonSkewProjection U a b * W c := by
    calc
      (∑ a, ∑ b, ∑ c, P a b c * U a b * W c) =
          ∑ a, ∑ b, (∑ c, P a b c * W c) * U a b := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro c _
        ring
      _ = ∑ a, ∑ b,
          (∑ c, P a b c * W c) * hamiltonSkewProjection U a b := hPsum
      _ = ∑ a, ∑ b, ∑ c,
          P a b c * hamiltonSkewProjection U a b * W c := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro c _
        ring
  rw [hK1, hK2, hPterm]

omit [SigmaCompactSpace M] in
private theorem hamiltonPerturbedCurvatureBlock_coordinates_symmetries
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (clock : HarnackClock) (x : M) {A : Type*}
    (basis : Module.Basis A Real (TangentSpace I x)) (psi : Real) :
    let K := hamiltonPerturbedCurvatureBlock
      (fun a b c d => tensor04StandardAt (I := I) (M := M)
        (S.base.rm04 clock.time x) (basis a) (basis b) (basis d) (basis c)) psi
    (forall a b c d, K a b c d = K c d a b) ∧
    (forall a b c d, K a b c d = -K b a c d) ∧
    (forall a b c d, K a b c d = -K a b d c) := by
  dsimp only
  classical
  let R := metricAlgebraicCurvatureTensorAt
    (I := I) (M := M) (S.base.metric clock.time) x
  have hR : IsAlgCurvForm (tensor04StandardAt (I := I) (M := M)
      (R : Tensor04At (I := I) (M := M) x)) := R.2
  have hfirst : forall a b c d,
      tensor04StandardAt (I := I) (M := M) (S.base.rm04 clock.time x)
        (basis a) (basis b) (basis d) (basis c) =
      -tensor04StandardAt (I := I) (M := M) (S.base.rm04 clock.time x)
        (basis b) (basis a) (basis d) (basis c) := by
    intro a b c d
    simpa only [R, metricAlgebraicCurvatureTensorAt_coe,
      SolutionOn.family, SolutionFamily.rm04, metricRm04_apply] using
      hR.anti_first (basis a) (basis b) (basis d) (basis c)
  have hlast : forall a b c d,
      tensor04StandardAt (I := I) (M := M) (S.base.rm04 clock.time x)
        (basis a) (basis b) (basis d) (basis c) =
      -tensor04StandardAt (I := I) (M := M) (S.base.rm04 clock.time x)
        (basis a) (basis b) (basis c) (basis d) := by
    intro a b c d
    simpa only [R, metricAlgebraicCurvatureTensorAt_coe,
      SolutionOn.family, SolutionFamily.rm04, metricRm04_apply] using
      hR.anti_last (basis a) (basis b) (basis d) (basis c)
  have hpair : forall a b c d,
      tensor04StandardAt (I := I) (M := M) (S.base.rm04 clock.time x)
        (basis a) (basis b) (basis d) (basis c) =
      tensor04StandardAt (I := I) (M := M) (S.base.rm04 clock.time x)
        (basis c) (basis d) (basis b) (basis a) := by
    intro a b c d
    have hp := hR.pair_swap (basis a) (basis b) (basis d) (basis c)
    have hf := hR.anti_first (basis d) (basis c) (basis a) (basis b)
    have hl := hR.anti_last (basis c) (basis d) (basis a) (basis b)
    dsimp [R] at hp hf hl
    have hmetric :
        tensor04StandardAt (I := I) (M := M)
            (metricRm04At (I := I) (M := M) (S.base.metric clock.time) x)
            (basis a) (basis b) (basis d) (basis c) =
          tensor04StandardAt (I := I) (M := M)
            (metricRm04At (I := I) (M := M) (S.base.metric clock.time) x)
            (basis c) (basis d) (basis b) (basis a) := by
      change metricRm04At (I := I) (M := M) (S.base.metric clock.time) x
          (vec4 (I := I) (basis a) (basis b) (basis d) (basis c)) =
        metricRm04At (I := I) (M := M) (S.base.metric clock.time) x
          (vec4 (I := I) (basis c) (basis d) (basis b) (basis a))
      linarith
    simpa only [SolutionOn.family, SolutionFamily.rm04, metricRm04_apply] using hmetric
  have hpfirst : forall a b c d : A,
      hamiltonMetricCurvatureBlockPerturbation psi a b c d =
        -hamiltonMetricCurvatureBlockPerturbation psi b a c d := by
    intro a b c d
    unfold hamiltonMetricCurvatureBlockPerturbation
    ring
  have hplast : forall a b c d : A,
      hamiltonMetricCurvatureBlockPerturbation psi a b c d =
        -hamiltonMetricCurvatureBlockPerturbation psi a b d c := by
    intro a b c d
    unfold hamiltonMetricCurvatureBlockPerturbation
    ring
  have hppair : forall a b c d : A,
      hamiltonMetricCurvatureBlockPerturbation psi a b c d =
        hamiltonMetricCurvatureBlockPerturbation psi c d a b := by
    intro a b c d
    have heq (i j : A) : (if i = j then (1 : Real) else 0) =
        if j = i then 1 else 0 := by
      by_cases h : i = j
      · rw [ite_eq_left h, ite_eq_left h.symm]
      · have h' : j ≠ i := fun hij : j = i => h hij.symm
        rw [ite_eq_right h, ite_eq_right h']
    unfold hamiltonMetricCurvatureBlockPerturbation
    rw [heq c a, heq d b, heq c b, heq d a]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro a b c d
    unfold hamiltonPerturbedCurvatureBlock
    dsimp only
    rw [hpair, hppair]
  · intro a b c d
    unfold hamiltonPerturbedCurvatureBlock
    dsimp only
    rw [hfirst, hpfirst]
    ring
  · intro a b c d
    unfold hamiltonPerturbedCurvatureBlock
    dsimp only
    rw [hlast, hplast]
    ring

omit [SigmaCompactSpace M] in
private theorem hamiltonP_coordinates_skew
    (g : SmoothRiemannianMetric I M) (x : M)
    {A : Type*}
    (basis : Module.Basis A Real (TangentSpace I x)) :
    forall a b c,
      hamiltonPAt (I := I) g x ![basis a, basis b, basis c] =
        -hamiltonPAt (I := I) g x ![basis b, basis a, basis c] := by
  intro a b c
  have habc : ![basis a, basis b, basis c] =
      vec3 (I := I) (basis a) (basis b) (basis c) := by
    funext i
    fin_cases i <;> rfl
  have hbac : ![basis b, basis a, basis c] =
      vec3 (I := I) (basis b) (basis a) (basis c) := by
    funext i
    fin_cases i <;> rfl
  rw [habc, hbac]
  exact hamiltonPAt_skew (I := I) g x (basis a) (basis b) (basis c)

omit [SigmaCompactSpace M] in
private theorem hamiltonPerturbedMBlock_coordinates_symm
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (clock : HarnackClock) (ht : clock.time ∈ D.regular) (x : M)
    {A : Type*}
    (basis : Module.Basis A Real (TangentSpace I x)) (phi : Real) :
    forall a b,
      hamiltonPerturbedMBlock clock
          (fun i j => hamiltonMAt (I := I) clock
            (S.base.metric clock.time) x ![basis i, basis j]) phi a b =
        hamiltonPerturbedMBlock clock
          (fun i j => hamiltonMAt (I := I) clock
            (S.base.metric clock.time) x ![basis i, basis j]) phi b a := by
  classical
  intro a b
  have hab : ![basis a, basis b] =
      vec2 (I := I) (basis a) (basis b) := by
    funext i
    fin_cases i <;> rfl
  have hba : ![basis b, basis a] =
      vec2 (I := I) (basis b) (basis a) := by
    funext i
    fin_cases i <;> rfl
  have hM := hamiltonMAt_symm (I := I) S clock ht x (basis a) (basis b)
  rw [← hab, ← hba] at hM
  change hamiltonMAt (I := I) clock (S.base.metric clock.time) x
      ![basis a, basis b] =
    hamiltonMAt (I := I) clock (S.base.metric clock.time) x
      ![basis b, basis a] at hM
  unfold hamiltonPerturbedMBlock
  dsimp only
  by_cases h : a = b
  · subst b
    rfl
  · have h' : b ≠ a := fun hba' : b = a => h hba'.symm
    rw [ite_eq_right h, ite_eq_right h', mul_zero, add_zero]
    simpa using hM

omit [SigmaCompactSpace M] in
private theorem hamiltonPerturbedBlockPSD_of_harnack_nonneg
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (clock : HarnackClock) (phi psi : Real) (x : M)
    {A : Type*} [Fintype A] [DecidableEq A]
    (basis : Module.Basis A Real (TangentSpace I x))
    (hinv : MetricInverseInBasis (I := I)
      (S.base.metric clock.time) x basis (identityInvMetric (Idx := A)))
    (hnonneg : forall
      (U : HamiltonHarnackTwoForm (TangentSpace I x))
      (W : Tensor0SSpace 1 I x),
        0 <= hamiltonPerturbedHarnackQuadraticAt
          (I := I) S clock phi psi x U W) :
    hamiltonBlockPSD
      (hamiltonPerturbedCurvatureBlock
        (fun a b c d => tensor04StandardAt (I := I) (M := M)
          (S.base.rm04 clock.time x) (basis a) (basis b) (basis d) (basis c))
        psi)
      (fun a b c => hamiltonPAt (I := I)
        (S.base.metric clock.time) x ![basis a, basis b, basis c])
      (hamiltonPerturbedMBlock clock
        (fun a b => hamiltonMAt (I := I) clock
          (S.base.metric clock.time) x ![basis a, basis b]) phi) := by
  classical
  let K := hamiltonPerturbedCurvatureBlock
    (fun a b c d => tensor04StandardAt (I := I) (M := M)
      (S.base.rm04 clock.time x) (basis a) (basis b) (basis d) (basis c)) psi
  let P := fun a b c => hamiltonPAt (I := I)
    (S.base.metric clock.time) x ![basis a, basis b, basis c]
  let Mblock := hamiltonPerturbedMBlock clock
    (fun a b => hamiltonMAt (I := I) clock
      (S.base.metric clock.time) x ![basis a, basis b]) phi
  change hamiltonBlockPSD K P Mblock
  intro U W
  have h := hnonneg
    (hamiltonTwoFormOfComponents (I := I) basis U)
    ((coordEquiv0S (I := I) basis _).symm
      (fun slots : Fin 1 -> A => W (slots 0)))
  rw [hamiltonPerturbedHarnackQuadraticAt_eq_block
    (I := I) S clock phi psi x
      (hamiltonTwoFormOfComponents (I := I) basis U)
      ((coordEquiv0S (I := I) basis _).symm
        (fun slots : Fin 1 -> A => W (slots 0))) basis hinv] at h
  have hskew : 0 <= hamiltonBlockQuadratic K P Mblock
      (fun a b => (U a b - U b a) / 2) W := by
    simpa only [K, P, Mblock,
      hamiltonTwoFormOfComponents_apply,
      hamiltonTensor0SOfCovectorComponents_apply] using h
  have hK := hamiltonPerturbedCurvatureBlock_coordinates_symmetries
    (I := I) S clock x basis psi
  have hP := hamiltonP_coordinates_skew
    (I := I) (S.base.metric clock.time) x basis
  rw [hamiltonBlockQuadratic_skew_projection K P Mblock U W
    hK.2.1 hK.2.2 hP]
  change 0 <= hamiltonBlockQuadratic K P Mblock
    (fun a b => (U a b - U b a) / 2) W
  exact hskew

omit [SigmaCompactSpace M] in
private theorem hamiltonPerturbedBlockJ_nonneg_of_harnack_nonneg_of_null
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (clock : HarnackClock) (ht : clock.time ∈ D.regular)
    (phi psi : Real) (x : M)
    {A : Type*} [Fintype A] [DecidableEq A]
    (basis : Module.Basis A Real (TangentSpace I x))
    (hinv : MetricInverseInBasis (I := I)
      (S.base.metric clock.time) x basis (identityInvMetric (Idx := A)))
    (hnonneg : forall
      (U : HamiltonHarnackTwoForm (TangentSpace I x))
      (W : Tensor0SSpace 1 I x),
        0 <= hamiltonPerturbedHarnackQuadraticAt
          (I := I) S clock phi psi x U W)
    (U : HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x)
    (hzero : hamiltonPerturbedHarnackQuadraticAt
      (I := I) S clock phi psi x U W = 0) :
    0 <= hamiltonBlockJ
      (hamiltonPerturbedCurvatureBlock
        (fun a b c d => tensor04StandardAt (I := I) (M := M)
          (S.base.rm04 clock.time x) (basis a) (basis b) (basis d) (basis c))
        psi)
      (fun a b c => hamiltonPAt (I := I)
        (S.base.metric clock.time) x ![basis a, basis b, basis c])
      (hamiltonPerturbedMBlock clock
        (fun a b => hamiltonMAt (I := I) clock
          (S.base.metric clock.time) x ![basis a, basis b]) phi)
      (fun a b => U ![basis a, basis b])
      (fun a => W ![basis a]) := by
  classical
  let K := hamiltonPerturbedCurvatureBlock
    (fun a b c d => tensor04StandardAt (I := I) (M := M)
      (S.base.rm04 clock.time x) (basis a) (basis b) (basis d) (basis c)) psi
  let P := fun a b c => hamiltonPAt (I := I)
    (S.base.metric clock.time) x ![basis a, basis b, basis c]
  let Mblock := hamiltonPerturbedMBlock clock
    (fun a b => hamiltonMAt (I := I) clock
      (S.base.metric clock.time) x ![basis a, basis b]) phi
  change 0 <= hamiltonBlockJ K P Mblock
    (fun a b => U ![basis a, basis b]) (fun a => W ![basis a])
  have hK := hamiltonPerturbedCurvatureBlock_coordinates_symmetries
    (I := I) S clock x basis psi
  have hP := hamiltonP_coordinates_skew
    (I := I) (S.base.metric clock.time) x basis
  have hM := hamiltonPerturbedMBlock_coordinates_symm
    (I := I) S clock ht x basis phi
  have hPSD := hamiltonPerturbedBlockPSD_of_harnack_nonneg
    (I := I) S clock phi psi x basis hinv hnonneg
  have hU : forall a b,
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
  have hzeroBlock : hamiltonBlockQuadratic K P Mblock
      (fun a b => U ![basis a, basis b]) (fun a => W ![basis a]) = 0 := by
    rw [← hamiltonPerturbedHarnackQuadraticAt_eq_block
      (I := I) S clock phi psi x U W basis hinv]
    exact hzero
  exact hamiltonBlockJ_nonneg_of_psd_quadratic_eq_zero
    K P Mblock (fun a b => U ![basis a, basis b])
      (fun a => W ![basis a]) hK.1 hK.2.1 hP hM hPSD hU hzeroBlock

omit [SigmaCompactSpace M] in
theorem hamiltonBlockJ_add_sigmaSquare_nonneg_of_harnack_nonneg
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (clock : HarnackClock) (ht : clock.time ∈ D.regular) (x : M)
    {A : Type*} [Fintype A] [DecidableEq A]
    (basis : Module.Basis A ℝ (TangentSpace I x))
    (horth : ∀ i j, (S.base.metric clock.time).inner x (basis i) (basis j) =
      if i = j then (1 : ℝ) else 0)
    (hnonneg : ∀ (U : HamiltonHarnackTwoForm (TangentSpace I x))
      (W : Tensor0SSpace 1 I x),
      0 ≤ hamiltonHarnackQuadraticAt (I := I) S clock x U W)
    (U : A → A → ℝ) (W : A → ℝ) (hU : ∀ a b, U a b = -U b a) :
    let K := fun a b c d => tensor04StandardAt (I := I) (M := M)
      (S.base.rm04 clock.time x) (basis a) (basis b) (basis d) (basis c)
    let P := fun a b c => hamiltonPAt (I := I)
      (S.base.metric clock.time) x ![basis a, basis b, basis c]
    let Mbar := fun a b => hamiltonMAt (I := I) clock
      (S.base.metric clock.time) x ![basis a, basis b]
    0 ≤ hamiltonBlockJ K P Mbar U W + hamiltonBlockSigmaSquare K P U W := by
  dsimp only
  have hinv := metricInverseInBasis_identity_of_orthonormal
    (S.base.metric clock.time) basis horth
  have hK := hamiltonPerturbedCurvatureBlock_coordinates_symmetries
    (I := I) S clock x basis 0
  have hM := hamiltonPerturbedMBlock_coordinates_symm
    (I := I) S clock ht x basis 0
  have hPSD := hamiltonPerturbedBlockPSD_of_harnack_nonneg
    (I := I) S clock 0 0 x basis hinv (by
      simpa only [hamiltonPerturbedHarnackQuadraticAt, zero_div, zero_mul, add_zero]
        using hnonneg)
  simp only [hamiltonPerturbedCurvatureBlock, hamiltonMetricCurvatureBlockPerturbation,
    hamiltonPerturbedMBlock, zero_div, zero_mul, add_zero] at hK hM
  simp only [hamiltonBlockPSD, hamiltonBlockQuadratic, hamiltonBlockPolarized,
    hamiltonPerturbedCurvatureBlock,
    hamiltonMetricCurvatureBlockPerturbation, hamiltonPerturbedMBlock,
    zero_div, zero_mul, add_zero] at hPSD
  rw [← hamiltonBlock_exact_evolution_eq_j_add_sigma_square]
  exact hamiltonBlock_exact_evolution_nonneg_of_psd _ _ _ U W
    hK.1 hK.2.1 (hamiltonP_coordinates_skew (S.base.metric clock.time) x basis)
    hM hPSD hU

omit [SigmaCompactSpace M] in
theorem HamiltonHarnack.hamilton_perturbed_harnack_exact_rhs_pos_of_null
    {D : RealTimeInterval} {n : Nat}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (clock : HarnackClock) (ht : clock.time ∈ D.regular) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      (S.base.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (K S0 B C phi Lphi psi psi' : Real)
    (hS0 : 0 ≤ S0) (helapsed : clock.elapsed ≤ S0)
    (hderiv : ∀ k : Nat, k ≤ 2 →
      nablaKRm04NormSqIntrinsic (I := I) S k clock.time x ≤ K)
    (hB : B = Real.sqrt K + (n : Real) * Real.sqrt K +
      (n : Real) * Real.sqrt K +
      S0 * ((n : Real) ^ 2 * Real.sqrt K +
        (n : Real) ^ 3 * (Real.sqrt K) ^ 2) +
      (n : Real) * Real.sqrt K / 2)
    (hCphi : 2 * (B + 1) * (n : Real) ^ 3 ≤ C)
    (hCpsiW : 2 * B * S0 * (n : Real) ^ 3 +
      4 * B * S0 ^ 2 * (n : Real) ^ 4 +
      B * S0 ^ 2 * (n : Real) ^ 2 +
      4 * B ^ 2 * S0 ^ 2 * (n : Real) ^ 2 +
      (n : Real) ^ 2 ≤ C)
    (hCpsiU : 4 * B * (n : Real) ^ 3 +
      (8 * B + 4) * (n : Real) ^ 4 + B * (n : Real) +
      2 * B * (n : Real) ^ 2 + 1 ≤ C)
    (hphi : 0 ≤ phi) (hpsi : 0 ≤ psi) (hpsi1 : psi ≤ 1)
    (hnonneg : ∀
      (U : HamiltonHarnackTwoForm (TangentSpace I x))
      (W : Tensor0SSpace 1 I x),
        0 ≤ hamiltonPerturbedHarnackQuadraticAt
          (I := I) S clock phi psi x U W)
    (U : HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x)
    (hzero : hamiltonPerturbedHarnackQuadraticAt
      (I := I) S clock phi psi x U W = 0)
    (hne : (U, W) ≠ 0)
    (hWcoefficient : 0 < Lphi / clock.elapsed + phi / clock.elapsed ^ 2 -
      C * psi / clock.elapsed ^ 2 - C * phi / clock.elapsed)
    (hUcoefficient : 0 < psi' - C * psi) :
    0 < perturbedBlockReaction S clock basis
      (fun i j => U ![basis i, basis j]) (fun i => W ![basis i]) phi psi Lphi psi' := by
  unfold perturbedBlockReaction blockReaction
  dsimp only
  classical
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
    metricNabla2Ric (I := I) (M := M) (S.base.metric clock.time) x
        (vec4 (I := I) (basis e) (basis a) (basis b) (basis c)) -
      metricNabla2Ric (I := I) (M := M) (S.base.metric clock.time) x
        (vec4 (I := I) (basis e) (basis b) (basis a) (basis c))
  let Uc : Fin n → Fin n → Real := fun a b => U ![basis a, basis b]
  let Wc : Fin n → Real := fun a => W ![basis a]
  have hU : ∀ a b, Uc a b = -Uc b a := by
    intro a b
    dsimp only [Uc]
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
  have hdiv : ∀ a b, (∑ e, nablaP e e a b) =
      hamiltonDivPAt (I := I) (S.base.metric clock.time) x
        (vec2 (I := I) (basis a) (basis b)) := by
    intro a b
    have hinvTrace := metricInverseInBasis_of_orthonormal
      (I := I) (S.base.metric clock.time) basis horth
    have htrace := hamiltonDivPAt_apply_eq_trace_hamiltonNablaP
      (I := I) (S.base.metric clock.time) basis
        (identityInvMetric (Idx := Fin n)) hinvTrace (basis a) (basis b)
    simp only [identityInvMetric, diagonalInvMetric, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at htrace
    symm
    simpa only [nablaP, hamiltonNablaPField_apply] using htrace
  have hMcomp : hamiltonMComponent clock R Ric
      (fun i j => ∑ e, nablaP e e i j) = fun a b =>
        hamiltonMOriginField (I := I) clock.origin clock.time
          (S.base.metric clock.time) x
            (vec2 (I := I) (basis a) (basis b)) := by
    funext a b
    simp_rw [hdiv]
    calc
      hamiltonMComponent clock R Ric
          (fun i j => hamiltonDivPAt (I := I)
            (S.base.metric clock.time) x
              (vec2 (I := I) (basis i) (basis j))) a b =
          hamiltonMAt (I := I) clock (S.family.metric clock.time) x
            (vec2 (I := I) (basis a) (basis b)) := by
        change hamiltonMComponent clock
            (fun i j k l => metricRm04 (I := I) (M := M)
              (S.family.metric clock.time) x
              (vec4 (I := I) (basis i) (basis j) (basis k) (basis l)))
            (fun i j => metricRicci (I := I) (M := M)
              (S.family.metric clock.time) x
              (vec2 (I := I) (basis i) (basis j)))
            (fun i j => hamiltonDivPAt (I := I)
              (S.family.metric clock.time) x
              (vec2 (I := I) (basis i) (basis j))) a b = _
        exact hamiltonMComponent_eq_hamiltonMAt_orthonormal
          (I := I) S hS clock ht x basis horth a b
      _ = hamiltonMAt (I := I) clock (S.base.metric clock.time) x
          (vec2 (I := I) (basis a) (basis b)) := rfl
      _ = hamiltonMOriginField (I := I) clock.origin clock.time
          (S.base.metric clock.time) x
            (vec2 (I := I) (basis a) (basis b)) := by
        rw [← hamiltonMOriginField_eq_hamiltonMAt (I := I) S hS clock ht x]
  have hM : ∀ a b,
      hamiltonMComponent clock R Ric
          (fun i j => ∑ e, nablaP e e i j) a b =
        hamiltonMComponent clock R Ric
          (fun i j => ∑ e, nablaP e e i j) b a := by
    intro a b
    rw [hMcomp]
    change hamiltonMOriginField (I := I) clock.origin clock.time (S.base.metric clock.time) x
        (vec2 (I := I) (basis a) (basis b)) =
      hamiltonMOriginField (I := I) clock.origin clock.time (S.base.metric clock.time) x
        (vec2 (I := I) (basis b) (basis a))
    rw [hamiltonMOriginField_eq_hamiltonMAt (I := I) S hS clock ht x]
    exact hamiltonMAt_symm (I := I) S clock ht x (basis a) (basis b)
  have heq := hamiltonPerturbedBlock_heat_product_eq_j_add_sigma_square
    clock R Ric nablaR nablaRic nablaP (fun _ _ _ => 0)
      phi Lphi psi psi' Uc Wc
      (hamilton_rm_components_symm_of_solution
        (I := I) S ⟨clock.time, ht⟩ x basis)
      (hamilton_nabla_rm_components_pair_symm_of_solution
        (I := I) S clock.time x basis horth)
      (by
        intro a b
        exact metricRicciAt_symm (I := I) (S.base.metric clock.time) x
          (basis a) (basis b))
      (by
        intro a b c
        exact metricNablaRic_last_two_symm
          (I := I) (M := M) (S.base.metric clock.time) x
            (basis a) (basis b) (basis c))
      (hamilton_curvature_ricci_trace_components_of_solution
        (I := I) S ⟨clock.time, ht⟩ x basis horth)
      (hamilton_contracted_curvature_derivative_components_of_solution
        (I := I) S clock.time x basis horth)
      (by intro e a b c; dsimp only [nablaP]; ring)
      hM hU
  have hreaction := hamiltonPerturbedBlock_reaction_ge_of_curvature_derivative_bound
    (I := I) S hS clock ht x basis horth K S0 B C
      phi Lphi psi psi' hS0 helapsed hderiv hB hCphi hCpsiW hCpsiU
      Uc Wc hU hphi hpsi hpsi1
  dsimp only at hreaction
  rw [heq] at hreaction
  have hPcomp : hamiltonPComponent nablaRic = fun a b c =>
      hamiltonPField (I := I) (S.base.metric clock.time) x
        (vec3 (I := I) (basis a) (basis b) (basis c)) := by
    funext a b c
    simp only [nablaRic, hamiltonPComponent, hamiltonPField_apply,
      hamiltonPAt_apply]
  rw [hPcomp, hMcomp] at hreaction
  have hinv : MetricInverseInBasis (I := I)
      (S.base.metric clock.time) x basis
      (identityInvMetric (Idx := Fin n)) :=
    metricInverseInBasis_of_orthonormal (I := I)
      (S.base.metric clock.time) basis horth
  have hJ := hamiltonPerturbedBlockJ_nonneg_of_harnack_nonneg_of_null
    (I := I) S clock ht phi psi x basis hinv hnonneg U W hzero
  have hPAtcomp :
      (fun a b c => hamiltonPAt (I := I)
        (S.base.metric clock.time) x ![basis a, basis b, basis c]) =
        fun a b c => hamiltonPAt (I := I)
          (S.base.metric clock.time) x
            (vec3 (I := I) (basis a) (basis b) (basis c)) := by
    funext a b c
    congr 1
    funext i
    fin_cases i <;> rfl
  have hMAtcomp :
      (fun a b => hamiltonMAt (I := I) clock
        (S.base.metric clock.time) x ![basis a, basis b]) =
        fun a b => hamiltonMOriginField (I := I) clock.origin clock.time
          (S.base.metric clock.time) x
            (vec2 (I := I) (basis a) (basis b)) := by
    funext a b
    calc
      hamiltonMAt (I := I) clock (S.base.metric clock.time) x
          ![basis a, basis b] =
          hamiltonMAt (I := I) clock (S.base.metric clock.time) x
            (vec2 (I := I) (basis a) (basis b)) := by
        congr 1
        funext i
        fin_cases i <;> rfl
      _ = hamiltonMOriginField (I := I) clock.origin clock.time (S.base.metric clock.time) x
          (vec2 (I := I) (basis a) (basis b)) := by
        rw [hamiltonMOriginField_eq_hamiltonMAt (I := I) S hS clock ht x]
  have hJ' : 0 ≤ hamiltonBlockJ
      (hamiltonPerturbedCurvatureBlock
        (fun a b c d => S.base.rm04 clock.time x
          (vec4 (I := I) (basis a) (basis b) (basis d) (basis c))) psi)
      (fun a b c => hamiltonPField (I := I)
        (S.base.metric clock.time) x
          (vec3 (I := I) (basis a) (basis b) (basis c)))
      (hamiltonPerturbedMBlock clock
        (fun a b => hamiltonMOriginField (I := I) clock.origin clock.time
          (S.base.metric clock.time) x
            (vec2 (I := I) (basis a) (basis b))) phi) Uc Wc := by
    rw [hPAtcomp, hMAtcomp] at hJ
    simpa only [Uc, Wc, tensor04StandardAt_apply, hamiltonPField_apply] using hJ
  have hSigma : 0 ≤ hamiltonBlockSigmaSquare
      (hamiltonPerturbedCurvatureBlock
        (fun a b c d => S.base.rm04 clock.time x
          (vec4 (I := I) (basis a) (basis b) (basis d) (basis c))) psi)
      (fun a b c => hamiltonPField (I := I)
        (S.base.metric clock.time) x
          (vec3 (I := I) (basis a) (basis b) (basis c))) Uc Wc := by
    unfold hamiltonBlockSigmaSquare
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  let W2 := ∑ i : Fin n, (Wc i) ^ 2
  let U2 := ∑ i : Fin n, ∑ j : Fin n, (Uc i j) ^ 2
  have hW2 : 0 ≤ W2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hU2 : 0 ≤ U2 := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hcarrier : 0 <
      (Lphi / clock.elapsed + phi / clock.elapsed ^ 2 -
          C * psi / clock.elapsed ^ 2 - C * phi / clock.elapsed) * W2 +
        (psi' - C * psi) * U2 := by
    by_cases hUz : U = 0
    · have hWz : W ≠ 0 := by
        intro hW
        apply hne
        simp only [hUz, hW, Prod.zero_eq_mk]
      have hWnorm : normSq0S (I := I) (S.base.metric clock.time) x 1 W = W2 := by
        exact normSq0S_one_identity_eq_sum (I := I) (S.base.metric clock.time) x basis
          (metricInverseInBasis_of_orthonormal (I := I) _ basis horth) W
      have hW2pos : 0 < W2 := by
        rw [← hWnorm]
        exact (tensor0SMetricData (I := I) (S.base.metric clock.time) x 1).inner_pos_of_ne_zero
          hWz
      exact add_pos_of_pos_of_nonneg (mul_pos hWcoefficient hW2pos)
        (mul_nonneg hUcoefficient.le hU2)
    · have hUtensor : U.toTensor0S ≠ 0 :=
        harnackTwoForm_toTensor0S_ne_zero (I := I) hUz
      have hUnorm : normSq0S (I := I) (S.base.metric clock.time) x 2
          U.toTensor0S = U2 := by
        exact normSq0S_two_identity_eq_sum (I := I) (S.base.metric clock.time) x basis
          (metricInverseInBasis_of_orthonormal (I := I) _ basis horth) U.toTensor0S
      have hU2pos : 0 < U2 := by
        rw [← hUnorm]
        exact (tensor0SMetricData (I := I) (S.base.metric clock.time) x 2).inner_pos_of_ne_zero
          hUtensor
      exact add_pos_of_nonneg_of_pos (mul_nonneg hWcoefficient.le hW2)
        (mul_pos hUcoefficient hU2pos)
  have hlower : 0 <
      hamiltonBlockJ
          (hamiltonPerturbedCurvatureBlock
            (fun a b c d => S.base.rm04 clock.time x
              (vec4 (I := I) (basis a) (basis b) (basis d) (basis c))) psi)
          (fun a b c => hamiltonPField (I := I)
            (S.base.metric clock.time) x
              (vec3 (I := I) (basis a) (basis b) (basis c)))
          (hamiltonPerturbedMBlock clock
            (fun a b => hamiltonMOriginField (I := I) clock.origin clock.time
              (S.base.metric clock.time) x
                (vec2 (I := I) (basis a) (basis b))) phi) Uc Wc +
        hamiltonBlockSigmaSquare
          (hamiltonPerturbedCurvatureBlock
            (fun a b c d => S.base.rm04 clock.time x
              (vec4 (I := I) (basis a) (basis b) (basis d) (basis c))) psi)
          (fun a b c => hamiltonPField (I := I)
            (S.base.metric clock.time) x
              (vec3 (I := I) (basis a) (basis b) (basis c))) Uc Wc +
        (Lphi / clock.elapsed + phi / clock.elapsed ^ 2 -
          C * psi / clock.elapsed ^ 2 - C * phi / clock.elapsed) * W2 +
        (psi' - C * psi) * U2 := by
    have hnonnegative : 0 ≤
        hamiltonBlockJ
            (hamiltonPerturbedCurvatureBlock
              (fun a b c d => S.base.rm04 clock.time x
                (vec4 (I := I) (basis a) (basis b) (basis d) (basis c))) psi)
            (fun a b c => hamiltonPField (I := I)
              (S.base.metric clock.time) x
                (vec3 (I := I) (basis a) (basis b) (basis c)))
            (hamiltonPerturbedMBlock clock
              (fun a b => hamiltonMOriginField (I := I) clock.origin clock.time
                (S.base.metric clock.time) x
                  (vec2 (I := I) (basis a) (basis b))) phi) Uc Wc +
          hamiltonBlockSigmaSquare
            (hamiltonPerturbedCurvatureBlock
              (fun a b c d => S.base.rm04 clock.time x
                (vec4 (I := I) (basis a) (basis b) (basis d) (basis c))) psi)
            (fun a b c => hamiltonPField (I := I)
              (S.base.metric clock.time) x
                (vec3 (I := I) (basis a) (basis b) (basis c))) Uc Wc :=
      add_nonneg hJ' hSigma
    simpa only [add_assoc] using
      add_pos_of_nonneg_of_pos hnonnegative hcarrier
  apply hlower.trans_le
  simpa only [R, Ric, Uc, Wc, W2, U2] using hreaction

end DifferentialGeometry.PDE.RicciFlow
