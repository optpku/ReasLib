/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Matrix.Quadratic
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Evolution.ShiBounds
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Distance.SlabExhaustion
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.NonnegativeCurvatureOperator

/-! # Curvature bounds and barrier localization -/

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
private theorem hamilton_weighted_two_mul_le
    {N B psi u w : Real}
    (hN : 0 < N) (hpsi : 0 < psi) :
    2 * B * u * w <=
      psi / (2 * N) * u ^ 2 + 2 * N * B ^ 2 / psi * w ^ 2 := by
  have hden : 0 < 2 * N * psi := by positivity
  have hscaled :
      (2 * N * psi) * (2 * B * u * w) <=
        (2 * N * psi) *
          (psi / (2 * N) * u ^ 2 + 2 * N * B ^ 2 / psi * w ^ 2) := by
    field_simp
    nlinarith [sq_nonneg (psi * u - 2 * N * B * w)]
  exact le_of_mul_le_mul_left hscaled hden

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem hamilton_mixed_term_abs_le
    {A : Type*} [Fintype A] [Nonempty A]
    (P : A -> A -> A -> Real)
    (U : A -> A -> Real) (W : A -> Real)
    (B psi : Real) (hpsi : 0 < psi)
    (hP : forall a b c, |P a b c| <= B) :
    |2 * (∑ a, ∑ b, ∑ c, P a b c * U a b * W c)| <=
      psi / 2 * (∑ a, ∑ b, (U a b) ^ 2) +
        2 * B ^ 2 * (Fintype.card A : Real) ^ 3 / psi *
          (∑ c, (W c) ^ 2) := by
  classical
  let N : Real := Fintype.card A
  have hN : 0 < N := by
    dsimp only [N]
    positivity
  have hterm : forall a b c,
      2 * |P a b c * U a b * W c| <=
        psi / (2 * N) * (U a b) ^ 2 +
          2 * N * B ^ 2 / psi * (W c) ^ 2 := by
    intro a b c
    rw [abs_mul, abs_mul]
    calc
      2 * (|P a b c| * |U a b| * |W c|) =
          2 * |P a b c| * |U a b| * |W c| := by ring
      _ <= 2 * B * |U a b| * |W c| := by
        have hpu := mul_le_mul_of_nonneg_right (hP a b c) (abs_nonneg (U a b))
        have hpuw := mul_le_mul_of_nonneg_right hpu (abs_nonneg (W c))
        nlinarith
      _ <= psi / (2 * N) * |U a b| ^ 2 +
          2 * N * B ^ 2 / psi * |W c| ^ 2 :=
        hamilton_weighted_two_mul_le hN hpsi
      _ = psi / (2 * N) * (U a b) ^ 2 +
          2 * N * B ^ 2 / psi * (W c) ^ 2 := by
        simp only [sq_abs]
  have hfirst :
      (∑ a, ∑ b, ∑ _c : A, psi / (2 * N) * (U a b) ^ 2) =
        psi / 2 * (∑ a, ∑ b, (U a b) ^ 2) := by
    have hcancel (u : Real) :
        N * (psi / (2 * N) * u ^ 2) = psi / 2 * u ^ 2 := by
      field_simp [ne_of_gt hN]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp_rw [show (Fintype.card A : Real) = N by rfl, hcancel]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
  have hsecond :
      (∑ _a : A, ∑ _b : A, ∑ c,
          2 * N * B ^ 2 / psi * (W c) ^ 2) =
        2 * B ^ 2 * (Fintype.card A : Real) ^ 3 / psi *
          (∑ c, (W c) ^ 2) := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [show (Fintype.card A : Real) = N by rfl]
    rw [show (∑ c, 2 * N * B ^ 2 / psi * (W c) ^ 2) =
        (2 * N * B ^ 2 / psi) * (∑ c, (W c) ^ 2) by
      rw [Finset.mul_sum]]
    ring
  calc
    |2 * (∑ a, ∑ b, ∑ c, P a b c * U a b * W c)| =
        2 * |∑ a, ∑ b, ∑ c, P a b c * U a b * W c| := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : Real) <= 2)]
    _ <= 2 * (∑ a, ∑ b, ∑ c, |P a b c * U a b * W c|) := by
      gcongr
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun a _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun b _ => Finset.abs_sum_le_sum_abs _ _))
    _ = ∑ a, ∑ b, ∑ c, 2 * |P a b c * U a b * W c| := by
      simp_rw [Finset.mul_sum]
    _ <= ∑ a, ∑ b, ∑ c,
        (psi / (2 * N) * (U a b) ^ 2 +
          2 * N * B ^ 2 / psi * (W c) ^ 2) := by
      exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        Finset.sum_le_sum fun c _ => hterm a b c
    _ = psi / 2 * (∑ a, ∑ b, (U a b) ^ 2) +
        2 * B ^ 2 * (Fintype.card A : Real) ^ 3 / psi *
          (∑ c, (W c) ^ 2) := by
      simp only [Finset.sum_add_distrib]
      rw [hfirst, hsecond]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem hamiltonPerturbedBlockQuadratic_ge_of_unshifted_bounds
    {A : Type*} [Fintype A] [Nonempty A]
    (clock : HarnackClock)
    (K : A -> A -> A -> A -> Real)
    (P : A -> A -> A -> Real)
    (Mbar Ric : A -> A -> Real)
    (phi psi B : Real)
    (U : A -> A -> Real) (W : A -> Real)
    (hU : forall a b, U a b = -U b a)
    (hK : 0 <= ∑ a, ∑ b, ∑ c, ∑ d,
      K a b c d * U a b * U c d)
    (hRic : 0 <= ∑ a, ∑ b, Ric a b * W a * W b)
    (hB : 0 <= B) (hpsi : 0 < psi)
    (hP : forall a b c, |P a b c| <= B)
    (hMbar : forall a b, |Mbar a b| <= B) :
    hamiltonBlockQuadratic
        (hamiltonPerturbedCurvatureBlock K psi) P
        (hamiltonPerturbedMBlock clock
          (fun a b => Mbar a b +
            (1 / (2 * clock.elapsed)) * Ric a b) phi) U W >=
      psi / 2 * (∑ a, ∑ b, (U a b) ^ 2) +
        (phi / clock.elapsed -
            B * (Fintype.card A : Real) -
            2 * B ^ 2 * (Fintype.card A : Real) ^ 3 / psi) *
          (∑ a, (W a) ^ 2) := by
  let U2 := ∑ a, ∑ b, (U a b) ^ 2
  let W2 := ∑ a, (W a) ^ 2
  let mixed := 2 * (∑ a, ∑ b, ∑ c, P a b c * U a b * W c)
  let mbarquad := ∑ a, ∑ b, Mbar a b * W a * W b
  let ricquad := ∑ a, ∑ b, Ric a b * W a * W b
  have hmixedAbs :
      |mixed| <= psi / 2 * U2 +
        2 * B ^ 2 * (Fintype.card A : Real) ^ 3 / psi * W2 := by
    exact hamilton_mixed_term_abs_le P U W B psi hpsi hP
  have hmixed :
      -(psi / 2 * U2 +
          2 * B ^ 2 * (Fintype.card A : Real) ^ 3 / psi * W2) <= mixed :=
    neg_le_of_abs_le hmixedAbs
  have hmbarquadAbs :
      |mbarquad| <= B * (Fintype.card A : Real) * W2 := by
    exact DifferentialGeometry.Tensor0SBundle.abs_quadratic_sum_le
      Mbar W B hB hMbar
  have hmbarquad :
      -(B * (Fintype.card A : Real) * W2) <= mbarquad :=
    neg_le_of_abs_le hmbarquadAbs
  have hshift : 0 <= (1 / (2 * clock.elapsed)) * ricquad :=
    mul_nonneg (one_div_pos.mpr (mul_pos (by norm_num) clock.elapsed_pos)).le hRic
  rw [hamiltonPerturbedBlockQuadratic_expand clock K P
    (fun a b => Mbar a b + (1 / (2 * clock.elapsed)) * Ric a b)
    phi psi U W hU]
  rw [hamiltonBlockQuadratic_eq_hamiltonQuadraticForm]
  unfold DifferentialGeometry.Analysis.Spectral.hamiltonQuadraticForm
  have hMsplit :
      (∑ a, ∑ b,
          (Mbar a b + (1 / (2 * clock.elapsed)) * Ric a b) * W a * W b) =
        mbarquad + (1 / (2 * clock.elapsed)) * ricquad := by
    dsimp only [mbarquad, ricquad]
    simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    ring_nf
  rw [hMsplit]
  change
    (∑ a, ∑ b, ∑ c, ∑ d, K a b c d * U a b * U c d) +
        mixed + (mbarquad + (1 / (2 * clock.elapsed)) * ricquad) +
          phi / clock.elapsed * W2 + psi * U2 >= _
  dsimp only [U2, W2, ricquad] at hK hmixed hmbarquad hshift ⊢
  ring_nf at hmixed hmbarquad hshift ⊢
  linarith

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem hamilton_curvature_block_coordinates_nonneg
    {x : M} {A : Type*} [Fintype A]
    (R : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (hR : R ∈ algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (basis : Module.Basis A Real (TangentSpace I x))
    (U : A -> A -> Real) :
    0 <= ∑ a, ∑ b, ∑ c, ∑ d,
      tensor04StandardAt (I := I) (M := M) (R : Tensor04At (I := I) (M := M) x)
        (basis a) (basis b) (basis d) (basis c) * U a b * U c d := by
  classical
  let e : Fin (Fintype.card (A × A)) ≃ A × A := (Fintype.equivFin (A × A)).symm
  let F : (A × A) -> (A × A) -> Real := fun p q =>
    U p.1 p.2 * U q.1 q.2 *
      tensor04StandardAt (I := I) (M := M) (R : Tensor04At (I := I) (M := M) x)
        (basis p.1) (basis p.2) (basis q.2) (basis q.1)
  have h := mem_algebraicCurvatureOperatorNonnegativeCone.mp hR
    (Fintype.card (A × A))
    (fun i => U (e i).1 (e i).2)
    (fun i => basis (e i).1) (fun i => basis (e i).2)
  unfold algebraicCurvatureOperatorQuadraticEval at h
  have heq :
      (∑ i : Fin (Fintype.card (A × A)),
          ∑ j : Fin (Fintype.card (A × A)), F (e i) (e j)) =
        ∑ p : A × A, ∑ q : A × A, F p q := by
    rw [Equiv.sum_comp e (fun p => ∑ j, F p (e j))]
    apply Finset.sum_congr rfl
    intro p _
    rw [Equiv.sum_comp e (F p)]
  have hF : 0 <= ∑ p : A × A, ∑ q : A × A, F p q := by
    rw [← heq]
    simpa only [F, e, mul_assoc] using h
  rw [Fintype.sum_prod_type] at hF
  simp_rw [Fintype.sum_prod_type] at hF
  have hfinal :
      (∑ a, ∑ b, ∑ c, ∑ d,
          tensor04StandardAt (I := I) (M := M) (R : Tensor04At (I := I) (M := M) x)
            (basis a) (basis b) (basis d) (basis c) * U a b * U c d) =
        ∑ a, ∑ b, ∑ c, ∑ d,
          U a b * U c d *
            tensor04StandardAt (I := I) (M := M) (R : Tensor04At (I := I) (M := M) x)
              (basis a) (basis b) (basis d) (basis c) := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [hfinal]
  simpa only [F] using hF

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem hamilton_ricci_coordinates_nonneg
    {x : M} {A : Type*} [Fintype A]
    (R : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (hR : R ∈ algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (basis : Module.Basis A Real (TangentSpace I x))
    (Ric : A -> A -> Real)
    (htrace : curvatureRicciTraceComponents
      (fun a b c d =>
        tensor04StandardAt (I := I) (M := M)
          (R : Tensor04At (I := I) (M := M) x)
          (basis a) (basis b) (basis c) (basis d)) Ric)
    (W : A -> Real) :
    0 <= ∑ a, ∑ b, Ric a b * W a * W b := by
  classical
  let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  have hsection : forall q : A,
      0 <= ∑ a, ∑ b,
        tensor04StandardAt (I := I) (M := M)
            (R : Tensor04At (I := I) (M := M) x)
            (basis q) (basis a) (basis b) (basis q) * W a * W b := by
    intro q
    let F : A -> A -> Real := fun a b =>
      W a * W b *
        tensor04StandardAt (I := I) (M := M)
          (R : Tensor04At (I := I) (M := M) x)
          (basis q) (basis a) (basis b) (basis q)
    have h := mem_algebraicCurvatureOperatorNonnegativeCone.mp hR
      (Fintype.card A) (fun i => W (e i))
      (fun _ => basis q) (fun i => basis (e i))
    unfold algebraicCurvatureOperatorQuadraticEval at h
    have heq :
        (∑ i : Fin (Fintype.card A), ∑ j : Fin (Fintype.card A),
            F (e i) (e j)) =
          ∑ a : A, ∑ b : A, F a b := by
      rw [Equiv.sum_comp e (fun a => ∑ j, F a (e j))]
      apply Finset.sum_congr rfl
      intro a _
      rw [Equiv.sum_comp e (F a)]
    calc
      0 <= ∑ a : A, ∑ b : A, F a b := by
        rw [← heq]
        simpa only [F, e, mul_assoc, mul_comm, mul_left_comm] using h
      _ = ∑ a, ∑ b,
          tensor04StandardAt (I := I) (M := M)
              (R : Tensor04At (I := I) (M := M) x)
              (basis q) (basis a) (basis b) (basis q) * W a * W b := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        dsimp only [F]
        ring
  have hsum : 0 <= ∑ q : A, ∑ a, ∑ b,
      tensor04StandardAt (I := I) (M := M)
          (R : Tensor04At (I := I) (M := M) x)
          (basis q) (basis a) (basis b) (basis q) * W a * W b :=
    Finset.sum_nonneg fun q _ => hsection q
  calc
    (∑ a, ∑ b, Ric a b * W a * W b) =
        ∑ a, ∑ b, (∑ q,
          tensor04StandardAt (I := I) (M := M)
            (R : Tensor04At (I := I) (M := M) x)
            (basis q) (basis a) (basis b) (basis q)) * W a * W b := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [htrace a b]
    _ = ∑ a, ∑ b, ∑ q,
        tensor04StandardAt (I := I) (M := M)
            (R : Tensor04At (I := I) (M := M) x)
            (basis q) (basis a) (basis b) (basis q) * W a * W b := by
      simp only [Finset.sum_mul]
    _ = ∑ a, ∑ q, ∑ b,
        tensor04StandardAt (I := I) (M := M)
            (R : Tensor04At (I := I) (M := M) x)
            (basis q) (basis a) (basis b) (basis q) * W a * W b := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ q, ∑ a, ∑ b,
        tensor04StandardAt (I := I) (M := M)
            (R : Tensor04At (I := I) (M := M) x)
            (basis q) (basis a) (basis b) (basis q) * W a * W b := by
      rw [Finset.sum_comm]
    _ >= 0 := hsum

omit [SigmaCompactSpace M] in
private theorem hamiltonPerturbedHarnackQuadraticAt_ge_of_unshifted_coefficients
    [NeZero (Module.finrank Real E)]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (clock : HarnackClock) (x : M)
    (phi psi B : Real)
    (U : HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x)
    (basis : Module.Basis (Fin (Module.finrank Real E)) Real (TangentSpace I x))
    (horth : forall i j,
      (S.base.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (hR : metricAlgebraicCurvatureTensorAt
      (I := I) (M := M) (S.base.metric clock.time) x ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (hB : 0 <= B) (hpsi : 0 < psi)
    (hP : forall a b c,
      |hamiltonPAt (I := I) (S.base.metric clock.time) x
        ![basis a, basis b, basis c]| <= B)
    (hMbar : forall a b,
      |hamiltonMbarAt (I := I) (S.base.metric clock.time) x
        ![basis a, basis b]| <= B) :
    hamiltonPerturbedHarnackQuadraticAt (I := I) S clock phi psi x U W >=
      psi / 2 * normSq0S (I := I) (S.base.metric clock.time) x 2 U.toTensor0S +
        (phi / clock.elapsed -
            B * (Module.finrank Real E : Real) -
            2 * B ^ 2 * (Module.finrank Real E : Real) ^ 3 / psi) *
          normSq0S (I := I) (S.base.metric clock.time) x 1 W := by
  classical
  have hinv : MetricInverseInBasis (I := I)
      (S.base.metric clock.time) x basis
      (identityInvMetric (Idx := Fin (Module.finrank Real E))) :=
    metricInverseInBasis_of_orthonormal (I := I)
      (S.base.metric clock.time) basis horth
  rw [hamiltonPerturbedHarnackQuadraticAt_eq_block
    (I := I) S clock phi psi x U W basis hinv]
  have hUskew : forall a b,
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
  have hK := hamilton_curvature_block_coordinates_nonneg
    (I := I)
    (metricAlgebraicCurvatureTensorAt
      (I := I) (M := M) (S.base.metric clock.time) x)
    hR basis (fun a b => U ![basis a, basis b])
  have htrace : curvatureRicciTraceComponents
      (fun a b c d => tensor04StandardAt (I := I) (M := M)
        (metricAlgebraicCurvatureTensorAt
          (I := I) (M := M) (S.base.metric clock.time) x :
            Tensor04At (I := I) (M := M) x)
        (basis a) (basis b) (basis c) (basis d))
      (fun a b => metricRicci (I := I) (M := M)
        (S.base.metric clock.time) x
        (vec2 (I := I) (basis a) (basis b))) := by
    intro a b
    symm
    simpa [metricAlgebraicCurvatureTensorAt_coe, metricRm04_apply,
      SolutionOn.family, SolutionFamily.rm04,
      SolutionOn.ricci, SolutionFamily.ricci] using
      (ricci_diag_eq_sum_rm04_diag_of_orthonormal
        (I := I) (S.base.metric clock.time) basis
        (S.ricci clock.time) (S.base.rm13 clock.time) (S.base.rm04 clock.time)
        (ricciTraceOfSolution (I := I) S clock.time)
        (solution_rm04LowersRm13At (I := I) S clock.time x) horth a b)
  have hRic := hamilton_ricci_coordinates_nonneg
    (I := I)
    (metricAlgebraicCurvatureTensorAt
      (I := I) (M := M) (S.base.metric clock.time) x)
    hR basis
    (fun a b => metricRicci (I := I) (M := M)
      (S.base.metric clock.time) x
      (vec2 (I := I) (basis a) (basis b))) htrace
    (fun a => W ![basis a])
  have hMform :
      (fun a b => hamiltonMAt (I := I) clock
        (S.base.metric clock.time) x ![basis a, basis b]) =
        fun a b =>
          hamiltonMbarAt (I := I) (S.base.metric clock.time) x
              ![basis a, basis b] +
            (1 / (2 * clock.elapsed)) *
              metricRicci (I := I) (M := M) (S.base.metric clock.time) x
                (vec2 (I := I) (basis a) (basis b)) := by
    funext a b
    have hslots : ![basis a, basis b] =
        vec2 (I := I) (basis a) (basis b) := by
      funext i
      fin_cases i <;> rfl
    rw [hslots]
    simp only [hamiltonMAt, Tensor0SSpace.add_apply,
      Tensor0SSpace.smul_apply, smul_eq_mul]
  rw [hMform]
  have hbound := hamiltonPerturbedBlockQuadratic_ge_of_unshifted_bounds clock
    (fun a b c d => tensor04StandardAt (I := I) (M := M)
      (S.base.rm04 clock.time x) (basis a) (basis b) (basis d) (basis c))
    (fun a b c => hamiltonPAt (I := I)
      (S.base.metric clock.time) x ![basis a, basis b, basis c])
    (fun a b => hamiltonMbarAt (I := I) (S.base.metric clock.time) x
      ![basis a, basis b])
    (fun a b => metricRicci (I := I) (M := M)
      (S.base.metric clock.time) x
      (vec2 (I := I) (basis a) (basis b)))
    phi psi B (fun a b => U ![basis a, basis b])
    (fun a => W ![basis a]) hUskew (by
      simpa only [metricAlgebraicCurvatureTensorAt_coe,
        SolutionOn.family, SolutionFamily.rm04, metricRm04_apply] using hK)
    hRic hB hpsi hP hMbar
  have hUnorm :
      normSq0S (I := I) (S.base.metric clock.time) x 2 U.toTensor0S =
        ∑ a, ∑ b, (U ![basis a, basis b]) ^ 2 := by
    exact Tensor0SBundle.normSq0S_two_identity_eq_sum
      (I := I) (S.base.metric clock.time) x basis hinv U.toTensor0S
  have hWnorm :
      normSq0S (I := I) (S.base.metric clock.time) x 1 W =
        ∑ a, (W ![basis a]) ^ 2 := by
    exact Tensor0SBundle.normSq0S_one_identity_eq_sum
      (I := I) (S.base.metric clock.time) x basis hinv W
  rw [hUnorm, hWnorm]
  simpa only [Fintype.card_fin] using hbound

private theorem exists_hamiltonPerturbedHarnackQuadratic_slab_lower_bound
    [I.Boundaryless] [NeZero (Module.finrank Real E)]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {alpha beta stop C : Real}
    (halphaBeta : alpha < beta)
    (hbetaStop : beta <= stop)
    (hslab : Set.Icc alpha stop ⊆ D.carrier)
    (hreg : Set.Ioc alpha stop ⊆ D.regular)
    (hcomplete : RiemannianMetricComplete (I := I) (S.base.metric alpha))
    (hC : 0 <= C)
    (hcurv : forall t, t ∈ Set.Icc alpha stop -> forall x : M,
      normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) <= C)
    (hR : forall t, t ∈ Set.Icc beta stop -> forall x : M,
      metricAlgebraicCurvatureTensorAt
        (I := I) (M := M) (S.base.metric t) x ∈
          algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    exists B : Real, 0 <= B ∧
      forall (clock : HarnackClock), clock.time ∈ Set.Icc beta stop ->
      forall (x : M), forall phi psi : Real, 0 < psi ->
      forall U : HamiltonHarnackTwoForm (TangentSpace I x),
      forall W : Tensor0SSpace 1 I x,
      hamiltonPerturbedHarnackQuadraticAt (I := I) S clock phi psi x U W >=
        psi / 2 * normSq0S (I := I) (S.base.metric clock.time) x 2 U.toTensor0S +
          (phi / clock.elapsed -
              B * (Module.finrank Real E : Real) -
              2 * B ^ 2 * (Module.finrank Real E : Real) ^ 3 / psi) *
            normSq0S (I := I) (S.base.metric clock.time) x 1 W := by
  obtain ⟨B, hB, hcoeff⟩ := hamilton_unshifted_coefficients_bound_on_slab
    (I := I) S hS halphaBeta hbetaStop hslab hreg hcomplete hC hcurv
  refine ⟨B, hB, ?_⟩
  intro clock htime x phi psi hpsi U W
  obtain ⟨basis0, horth0⟩ := exists_orthonormal_basis
    (I := I) (S.base.metric clock.time) x
  have hdim : Module.finrank Real (TangentSpace I x) = Module.finrank Real E := rfl
  let basis : Module.Basis (Fin (Module.finrank Real E)) Real (TangentSpace I x) :=
    basis0.reindex (finCongr hdim)
  have horth : forall i j,
      (S.base.metric clock.time).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0 := by
    intro i j
    simp only [basis, Module.Basis.reindex_apply]
    rw [horth0]
    simp
  have hbounds := hcoeff clock.time htime x basis horth
  apply hamiltonPerturbedHarnackQuadraticAt_ge_of_unshifted_coefficients
    (I := I) S clock x phi psi B U W basis horth (hR clock.time htime x)
      hB hpsi
  · intro a b c
    have hslots : ![basis a, basis b, basis c] =
        vec3 (I := I) (basis a) (basis b) (basis c) := by
      funext i
      fin_cases i <;> rfl
    rw [hslots, hamiltonPAt, hamiltonP_apply]
    exact hbounds.1 a b c
  · intro a b
    have hslots : ![basis a, basis b] =
        vec2 (I := I) (basis a) (basis b) := by
      funext i
      fin_cases i <;> rfl
    rw [hslots]
    exact hbounds.2 a b

def HamiltonHarnack.hamiltonBarrierPhi
    (epsilon A origin : Real) (h : M -> Real) (t : Real) (x : M) : Real :=
  epsilon * Real.exp (A * (t - origin)) * h x

def HamiltonHarnack.hamiltonBarrierPsi
    (kappa epsilon B origin t : Real) : Real :=
  kappa * epsilon * Real.exp (B * (t - origin))

theorem HamiltonHarnack.exists_hamilton_barrier_parameters
    {C Ch S : Real} (hC : 0 <= C) (hCh : 0 <= Ch) :
    exists A B kappa : Real,
      0 < kappa ∧ C < A - Ch ∧ C < B ∧
        forall s, s ∈ Set.Icc (0 : Real) S ->
          C * kappa * Real.exp ((B - A) * s) < 1 := by
  let A := C + Ch + 1
  let B := A + 1
  let kappa := (2 * (C + 1) * Real.exp S)⁻¹
  have hC1 : 0 < C + 1 := by linarith
  have hden : 0 < 2 * (C + 1) * Real.exp S := by positivity
  refine ⟨A, B, kappa, inv_pos.mpr hden, ?_, ?_, ?_⟩
  · dsimp only [A]
    linarith
  · dsimp only [B, A]
    linarith
  · intro s hs
    have hexp : Real.exp s <= Real.exp S := Real.exp_le_exp.mpr hs.2
    have hfactor : 0 <= C * kappa := mul_nonneg hC (inv_pos.mpr hden).le
    calc
      C * kappa * Real.exp ((B - A) * s) =
          C * kappa * Real.exp s := by
            congr 2
            dsimp only [B]
            ring
      _ <= C * kappa * Real.exp S :=
        mul_le_mul_of_nonneg_left hexp hfactor
      _ = C / (2 * (C + 1)) := by
        dsimp only [kappa]
        field_simp [Real.exp_ne_zero]
      _ < 1 := by
        rw [div_lt_one (by positivity : 0 < 2 * (C + 1))]
        linarith

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] [TopologicalSpace M] in
theorem HamiltonHarnack.hamilton_barrier_phi_gt_control_mul_psi
    {C A B kappa epsilon origin stop t h : Real} {x : M}
    (hclock : origin <= t) (htstop : t <= stop)
    (hepsilon : 0 < epsilon) (hh : 1 <= h)
    (hsmall : forall s, s ∈ Set.Icc (0 : Real) (stop - origin) ->
      C * kappa * Real.exp ((B - A) * s) < 1) :
    C * hamiltonBarrierPsi kappa epsilon B origin t <
      hamiltonBarrierPhi (M := M) epsilon A origin (fun _ => h) t x := by
  have htau : t - origin ∈ Set.Icc (0 : Real) (stop - origin) := by
    constructor <;> linarith
  have hfactor : 0 < epsilon * Real.exp (A * (t - origin)) := by
    positivity
  have hstrict : C * kappa * Real.exp ((B - A) * (t - origin)) < h :=
    (hsmall (t - origin) htau).trans_le hh
  have hexp : Real.exp (B * (t - origin)) =
      Real.exp (A * (t - origin)) *
        Real.exp ((B - A) * (t - origin)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold hamiltonBarrierPsi hamiltonBarrierPhi
  rw [hexp]
  nlinarith

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem HamiltonHarnack.hamilton_barrier_psi_derivative_gt_control_mul_psi
    {C B kappa epsilon origin t : Real}
    (hCB : C < B) (hkappa : 0 < kappa) (hepsilon : 0 < epsilon) :
    C * hamiltonBarrierPsi kappa epsilon B origin t <
      B * hamiltonBarrierPsi kappa epsilon B origin t := by
  have hpsi : 0 < hamiltonBarrierPsi kappa epsilon B origin t := by
    unfold hamiltonBarrierPsi
    positivity
  exact mul_lt_mul_of_pos_right hCB hpsi

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem HamiltonHarnack.hamilton_barrier_supported_phi_heat_gt_control_mul_phi
    {C Ch A epsilon origin t h lap : Real}
    (hCA : C < A - Ch) (hepsilon : 0 < epsilon)
    (hh : 1 <= h) (hlap : lap <= Ch * h) :
    C * (epsilon * Real.exp (A * (t - origin)) * h) <
      A * (epsilon * Real.exp (A * (t - origin)) * h) -
        epsilon * Real.exp (A * (t - origin)) * lap := by
  let factor := epsilon * Real.exp (A * (t - origin))
  have hfactor : 0 < factor := by
    dsimp only [factor]
    positivity
  have hphi : 0 < factor * h :=
    mul_pos hfactor (lt_of_lt_of_le zero_lt_one hh)
  have hlapScaled : factor * lap <= Ch * (factor * h) := by
    calc
      factor * lap <= factor * (Ch * h) :=
        mul_le_mul_of_nonneg_left hlap hfactor.le
      _ = Ch * (factor * h) := by ring
  dsimp only [factor] at hphi hlapScaled ⊢
  nlinarith

private theorem exists_hamilton_barrier_early_interval
    {B n kappa epsilon S : Real}
    (hB : 0 <= B) (hn : 0 <= n) (hkappa : 0 < kappa)
    (hepsilon : 0 < epsilon) (hS : 0 < S) :
    exists eta : Real, 0 < eta ∧ eta <= S ∧
      forall tau phi psi : Real, 0 < tau -> tau <= eta ->
        epsilon <= phi -> kappa * epsilon <= psi ->
        0 < phi / tau - B * n - 2 * B ^ 2 * n ^ 3 / psi := by
  let D := B * n + 2 * B ^ 2 * n ^ 3 / (kappa * epsilon)
  have hke : 0 < kappa * epsilon := mul_pos hkappa hepsilon
  have hD : 0 <= D := by
    dsimp only [D]
    positivity
  let eta := min S (epsilon / (2 * (D + 1)))
  have hden : 0 < 2 * (D + 1) := by positivity
  have heta : 0 < eta := lt_min hS (div_pos hepsilon hden)
  refine ⟨eta, heta, min_le_left _ _, ?_⟩
  intro tau phi psi htau htauEta hphi hpsi
  have htauRatio : tau <= epsilon / (2 * (D + 1)) :=
    htauEta.trans (min_le_right _ _)
  have hDmul : D * tau < epsilon := by
    calc
      D * tau <= D * (epsilon / (2 * (D + 1))) :=
        mul_le_mul_of_nonneg_left htauRatio hD
      _ < epsilon := by
        rw [show D * (epsilon / (2 * (D + 1))) =
          D * epsilon / (2 * (D + 1)) by ring]
        apply (div_lt_iff₀ hden).2
        nlinarith [mul_pos hepsilon (show 0 < D + 2 by linarith)]
  have hDdiv : D < epsilon / tau := (lt_div_iff₀ htau).2 hDmul
  have hphiDiv : epsilon / tau <= phi / tau :=
    div_le_div_of_nonneg_right hphi htau.le
  have hnum : 0 <= 2 * B ^ 2 * n ^ 3 := by positivity
  have hfrac :
      2 * B ^ 2 * n ^ 3 / psi <=
        2 * B ^ 2 * n ^ 3 / (kappa * epsilon) :=
    div_le_div_of_nonneg_left hnum hke hpsi
  dsimp only [D] at hDdiv
  linarith

private theorem hamilton_barrier_tail_coefficient_pos
    {B n kappa epsilon S tau h phi psi : Real}
    (hB : 0 <= B) (hn : 0 <= n) (hkappa : 0 < kappa)
    (hepsilon : 0 < epsilon) (hS : 0 < S)
    (htau : 0 < tau) (htauS : tau <= S)
    (hphi : epsilon * h <= phi) (hpsi : kappa * epsilon <= psi)
    (hh : S / epsilon *
        (B * n + 2 * B ^ 2 * n ^ 3 / (kappa * epsilon) + 1) < h) :
    0 < phi / tau - B * n - 2 * B ^ 2 * n ^ 3 / psi := by
  have hke : 0 < kappa * epsilon := mul_pos hkappa hepsilon
  have hD : 0 <= B * n + 2 * B ^ 2 * n ^ 3 / (kappa * epsilon) := by
    positivity
  have hhpos : 0 < h := by
    have : 0 <= S / epsilon *
        (B * n + 2 * B ^ 2 * n ^ 3 / (kappa * epsilon) + 1) := by
      positivity
    linarith
  have hscale :
      B * n + 2 * B ^ 2 * n ^ 3 / (kappa * epsilon) + 1 <
        epsilon * h / S := by
    apply (lt_div_iff₀ hS).2
    calc
      (B * n + 2 * B ^ 2 * n ^ 3 / (kappa * epsilon) + 1) * S =
          epsilon * (S / epsilon *
            (B * n + 2 * B ^ 2 * n ^ 3 / (kappa * epsilon) + 1)) := by
        field_simp
      _ < epsilon * h := mul_lt_mul_of_pos_left hh hepsilon
  have hphiTau : epsilon * h / S <= phi / tau := by
    have hfirst : epsilon * h / S <= epsilon * h / tau := by
      exact div_le_div_of_nonneg_left
        (mul_nonneg hepsilon.le hhpos.le) htau htauS
    exact hfirst.trans (div_le_div_of_nonneg_right hphi htau.le)
  have hnum : 0 <= 2 * B ^ 2 * n ^ 3 := by positivity
  have hfrac :
      2 * B ^ 2 * n ^ 3 / psi <=
        2 * B ^ 2 * n ^ 3 / (kappa * epsilon) :=
    div_le_div_of_nonneg_left hnum hke hpsi
  linarith

omit [SigmaCompactSpace M] in
private theorem hamiltonPerturbedHarnackQuadraticAt_pos_of_lower_bound
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (clock : HarnackClock) (x : M)
    (phi psi coefficient : Real)
    (U : HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x)
    (hpsi : 0 < psi) (hcoefficient : 0 < coefficient)
    (hne : (U, W) ≠ 0)
    (hlower :
      hamiltonPerturbedHarnackQuadraticAt (I := I) S clock phi psi x U W >=
        psi / 2 * normSq0S (I := I) (S.base.metric clock.time) x 2
            U.toTensor0S +
          coefficient *
            normSq0S (I := I) (S.base.metric clock.time) x 1 W) :
    0 < hamiltonPerturbedHarnackQuadraticAt
      (I := I) S clock phi psi x U W := by
  by_cases hU : U = 0
  · have hW : W ≠ 0 := by
      intro hW
      apply hne
      simp [hU, hW]
    have hfirst : 0 <=
        psi / 2 * normSq0S (I := I) (S.base.metric clock.time) x 2
          U.toTensor0S :=
      mul_nonneg (div_nonneg hpsi.le (by norm_num))
        (normSq0S_nonneg (I := I) (S.base.metric clock.time) x 2 U.toTensor0S)
    have hsecond : 0 < coefficient *
        normSq0S (I := I) (S.base.metric clock.time) x 1 W :=
      mul_pos hcoefficient
        ((tensor0SMetricData (I := I) (S.base.metric clock.time) x 1).inner_pos_of_ne_zero
          hW)
    exact (add_pos_of_nonneg_of_pos hfirst hsecond).trans_le hlower
  · have hfirst : 0 <
        psi / 2 * normSq0S (I := I) (S.base.metric clock.time) x 2
          U.toTensor0S :=
      mul_pos (div_pos hpsi (by norm_num))
        ((tensor0SMetricData (I := I) (S.base.metric clock.time) x 2).inner_pos_of_ne_zero
          (harnackTwoForm_toTensor0S_ne_zero (I := I) hU))
    have hsecond : 0 <= coefficient *
        normSq0S (I := I) (S.base.metric clock.time) x 1 W :=
      mul_nonneg hcoefficient.le
        (normSq0S_nonneg (I := I) (S.base.metric clock.time) x 1 W)
    exact (add_pos_of_pos_of_nonneg hfirst hsecond).trans_le hlower

theorem HamiltonHarnack.exists_hamiltonPerturbedHarnackQuadratic_barrier_localization
    [I.Boundaryless] [NeZero (Module.finrank Real E)]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {alphaMinus origin stop C A B kappa epsilon : Real}
    (hbuffer : alphaMinus < origin)
    (horiginStop : origin < stop)
    (hslab : Set.Icc alphaMinus stop ⊆ D.carrier)
    (hreg : Set.Ioc alphaMinus stop ⊆ D.regular)
    (hcomplete : RiemannianMetricComplete (I := I) (S.base.metric alphaMinus))
    (hC : 0 <= C)
    (hcurv : forall t, t ∈ Set.Icc alphaMinus stop -> forall x : M,
      normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) <= C)
    (hR : forall t, t ∈ Set.Icc origin stop -> forall x : M,
      metricAlgebraicCurvatureTensorAt
        (I := I) (M := M) (S.base.metric t) x ∈
          algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (hA : 0 <= A) (hB : 0 <= B) (hkappa : 0 < kappa)
    (hepsilon : 0 < epsilon)
    (h : M -> Real) (hproper : IsProperMap h) (hh : forall x, 1 <= h x) :
    exists eta : Real, exists K : Set M,
      0 < eta ∧ eta <= stop - origin ∧ IsCompact K ∧
        (forall clock : HarnackClock, clock.origin = origin ->
          clock.time ∈ Set.Ioc origin (origin + eta) -> forall x : M,
          forall U : HamiltonHarnackTwoForm (TangentSpace I x),
          forall W : Tensor0SSpace 1 I x, (U, W) ≠ 0 ->
            0 < hamiltonPerturbedHarnackQuadraticAt (I := I) S
              clock
              (hamiltonBarrierPhi epsilon A origin h clock.time x)
              (hamiltonBarrierPsi kappa epsilon B origin clock.time) x U W) ∧
        (forall clock : HarnackClock, clock.origin = origin ->
          clock.time ∈ Set.Icc (origin + eta) stop -> forall x : M,
          x ∉ K -> forall U : HamiltonHarnackTwoForm (TangentSpace I x),
          forall W : Tensor0SSpace 1 I x, (U, W) ≠ 0 ->
            0 < hamiltonPerturbedHarnackQuadraticAt (I := I) S
              clock
              (hamiltonBarrierPhi epsilon A origin h clock.time x)
              (hamiltonBarrierPsi kappa epsilon B origin clock.time) x U W) := by
  obtain ⟨B0, hB0, hlower⟩ :=
    exists_hamiltonPerturbedHarnackQuadratic_slab_lower_bound
      (I := I) S hS hbuffer horiginStop.le hslab hreg hcomplete hC hcurv hR
  let n : Real := Module.finrank Real E
  have hn : 0 <= n := by positivity
  obtain ⟨eta, heta, hetaS, hearlyCoefficient⟩ :=
    exists_hamilton_barrier_early_interval hB0 hn hkappa hepsilon
      (sub_pos.mpr horiginStop)
  let threshold : Real := (stop - origin) / epsilon *
    (B0 * n + 2 * B0 ^ 2 * n ^ 3 / (kappa * epsilon) + 1)
  let K : Set M := h ⁻¹' Set.Icc 1 threshold
  have hK : IsCompact K := hproper.isCompact_preimage isCompact_Icc
  refine ⟨eta, K, heta, hetaS, hK, ?_, ?_⟩
  · intro clock hclock ht x U W hne
    rcases ht with ⟨htorigin, htupper⟩
    have htstop : clock.time <= stop := by linarith
    have htime : clock.time ∈ Set.Icc origin stop := ⟨htorigin.le, htstop⟩
    have htau : 0 < clock.elapsed := clock.elapsed_pos
    have htauEta : clock.elapsed <= eta := by
      rw [HarnackClock.elapsed, hclock]
      linarith
    have hAexp : 1 <= Real.exp (A * (clock.time - origin)) :=
      Real.one_le_exp (mul_nonneg hA (sub_nonneg.mpr htorigin.le))
    have hBexp : 1 <= Real.exp (B * (clock.time - origin)) :=
      Real.one_le_exp (mul_nonneg hB (sub_nonneg.mpr htorigin.le))
    have hphi : epsilon <=
        hamiltonBarrierPhi epsilon A origin h clock.time x := by
      calc
        epsilon <= epsilon * Real.exp (A * (clock.time - origin)) := by
          simpa using mul_le_mul_of_nonneg_left hAexp hepsilon.le
        _ = epsilon * Real.exp (A * (clock.time - origin)) * 1 := by ring
        _ <= epsilon * Real.exp (A * (clock.time - origin)) * h x :=
          mul_le_mul_of_nonneg_left (hh x)
            (mul_nonneg hepsilon.le (Real.exp_nonneg _))
        _ = hamiltonBarrierPhi epsilon A origin h clock.time x := rfl
    have hpsiLower : kappa * epsilon <=
        hamiltonBarrierPsi kappa epsilon B origin clock.time := by
      calc
        kappa * epsilon = kappa * epsilon * 1 := by ring
        _ <= kappa * epsilon * Real.exp (B * (clock.time - origin)) :=
          mul_le_mul_of_nonneg_left hBexp (mul_pos hkappa hepsilon).le
        _ = hamiltonBarrierPsi kappa epsilon B origin clock.time := rfl
    have hpsi : 0 <
        hamiltonBarrierPsi kappa epsilon B origin clock.time := by
      unfold hamiltonBarrierPsi
      positivity
    have hcoefficient := hearlyCoefficient clock.elapsed
      (hamiltonBarrierPhi epsilon A origin h clock.time x)
      (hamiltonBarrierPsi kappa epsilon B origin clock.time)
      htau htauEta hphi hpsiLower
    have hQ := hlower clock htime x
      (hamiltonBarrierPhi epsilon A origin h clock.time x)
      (hamiltonBarrierPsi kappa epsilon B origin clock.time) hpsi U W
    exact hamiltonPerturbedHarnackQuadraticAt_pos_of_lower_bound
      (I := I) S clock x _ _ _ U W hpsi hcoefficient hne hQ
  · intro clock hclock ht x hxK U W hne
    rcases ht with ⟨htlower, htstop⟩
    have horiginT : origin < clock.time :=
      lt_of_lt_of_le (lt_add_of_pos_right origin heta) htlower
    have htime : clock.time ∈ Set.Icc origin stop :=
      ⟨horiginT.le, htstop⟩
    have htau : 0 < clock.elapsed := clock.elapsed_pos
    have htauS : clock.elapsed <= stop - origin := by
      rw [HarnackClock.elapsed, hclock]
      linarith
    have hxThreshold : threshold < h x := by
      by_contra hnot
      apply hxK
      exact ⟨hh x, le_of_not_gt hnot⟩
    have hAexp : 1 <= Real.exp (A * (clock.time - origin)) :=
      Real.one_le_exp (mul_nonneg hA (sub_nonneg.mpr horiginT.le))
    have hBexp : 1 <= Real.exp (B * (clock.time - origin)) :=
      Real.one_le_exp (mul_nonneg hB (sub_nonneg.mpr horiginT.le))
    have hphi : epsilon * h x <=
        hamiltonBarrierPhi epsilon A origin h clock.time x := by
      calc
        epsilon * h x = epsilon * 1 * h x := by ring
        _ <= epsilon * Real.exp (A * (clock.time - origin)) * h x := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hAexp hepsilon.le) (le_trans zero_le_one (hh x))
        _ = hamiltonBarrierPhi epsilon A origin h clock.time x := rfl
    have hpsiLower : kappa * epsilon <=
        hamiltonBarrierPsi kappa epsilon B origin clock.time := by
      calc
        kappa * epsilon = kappa * epsilon * 1 := by ring
        _ <= kappa * epsilon * Real.exp (B * (clock.time - origin)) :=
          mul_le_mul_of_nonneg_left hBexp (mul_pos hkappa hepsilon).le
        _ = hamiltonBarrierPsi kappa epsilon B origin clock.time := rfl
    have hpsi : 0 <
        hamiltonBarrierPsi kappa epsilon B origin clock.time := by
      unfold hamiltonBarrierPsi
      positivity
    have hcoefficient := hamilton_barrier_tail_coefficient_pos
      hB0 hn hkappa hepsilon (sub_pos.mpr horiginStop)
      htau htauS hphi hpsiLower (by
        simpa only [threshold, n] using hxThreshold)
    have hQ := hlower clock htime x
      (hamiltonBarrierPhi epsilon A origin h clock.time x)
      (hamiltonBarrierPsi kappa epsilon B origin clock.time) hpsi U W
    exact hamiltonPerturbedHarnackQuadraticAt_pos_of_lower_bound
      (I := I) S clock x _ _ _ U W hpsi hcoefficient hne hQ

end DifferentialGeometry.PDE.RicciFlow
