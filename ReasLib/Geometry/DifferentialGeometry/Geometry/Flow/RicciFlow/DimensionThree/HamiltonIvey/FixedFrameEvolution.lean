/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.CurvatureEvolution
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.InverseMetric
import ReasLib.Geometry.DifferentialGeometry.Tensor.RSTensor.Coordinates.Expansion
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.Components.ChangeOfBasis

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

section FixedFrame

open DifferentialGeometry.Dim3Reaction

open scoped Matrix

variable {x : M}

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E] [SigmaCompactSpace M]
  [T2Space M] [IsManifold I 1 M] in
private lemma fixedFrame_metricComp_eq_sum
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real)
    (e : Fin 3 → TangentSpace I x)
    (f : Module.Basis (Fin 3) Real (TangentSpace I x))
    (P : Fin 3 → Fin 3 → ℝ)
    (hP : ∀ i j : Fin 3, P j i = f.repr (e i) j)
    (horth : ∀ i j : Fin 3, (S.base.metric t).inner x (f i) (f j) = delta3 i j)
    (i j : Fin 3) :
    (S.base.metric t).inner x (e i) (e j) =
      ∑ a : Fin 3, P a i * P a j := by
  have h := pullbackComponents_of_basis P f e hP
    (metricTensor0S (S.base.metric t) x) (slots2 i j)
  rw [pullbackComponents_slots2] at h
  change metricTensor0S (S.base.metric t) x (e ∘ slots2 i j) =
    ∑ a, ∑ b, P a i * P b j * metricTensor0S (S.base.metric t) x (f ∘ slots2 a b) at h
  simpa [slots2, horth, delta3] using h

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E] [SigmaCompactSpace M]
  [T2Space M] [IsManifold I 1 M] in
private lemma fixedFrame_ginvP_eq_kd
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real)
    (e : Fin 3 → TangentSpace I x)
    (f : Module.Basis (Fin 3) Real (TangentSpace I x))
    (P : Fin 3 → Fin 3 → ℝ)
    (gInvAt : Fin 3 → Fin 3 → ℝ)
    (hP : ∀ i j : Fin 3, P j i = f.repr (e i) j)
    (horth : ∀ i j : Fin 3, (S.base.metric t).inner x (f i) (f j) = delta3 i j)
    (hginv : ∀ i j : Fin 3, (∑ k : Fin 3, gInvAt i k * (S.base.metric t).inner x (e k) (e j)) = delta3 i j)
    (E G : Fin 3) :
    (∑ e0 : Fin 3, ∑ g0 : Fin 3, P E e0 * gInvAt e0 g0 * P G g0) = delta3 E G := by
  classical
  let Pm : Matrix (Fin 3) (Fin 3) ℝ := fun a i => P a i
  let Gm : Matrix (Fin 3) (Fin 3) ℝ := fun i j => (S.base.metric t).inner x (e i) (e j)
  let Gi : Matrix (Fin 3) (Fin 3) ℝ := gInvAt
  have hg : Gm = Matrix.transpose Pm * Pm := by
    ext i j
    simp only [Gm, Pm]
    exact fixedFrame_metricComp_eq_sum (I := I) (M := M) S t e f P hP horth i j
  have hgi : Gi * Gm = 1 := by
    ext i j
    change (∑ k : Fin 3, gInvAt i k * (S.base.metric t).inner x (e k) (e j)) =
      if i = j then 1 else 0
    simpa only [delta3] using hginv i j
  have h1 : (Gi * Matrix.transpose Pm) * Pm = 1 := by
    rw [Matrix.mul_assoc, ← hg]
    exact hgi
  have h2 : Pm * (Gi * Matrix.transpose Pm) = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq (R := ℝ) (m := Fin 3) (n := Fin 3) rfl).mp h1
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum,
    Matrix.one_apply, delta3, mul_assoc] using congrFun (congrFun h2 E) G

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
lemma rm04Comp_ortho_eq_rm
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real)
    (hdim : Module.finrank Real (TangentSpace I x) = 3)
    (f : Module.Basis (Fin 3) Real (TangentSpace I x))
    (horth : ∀ i j : Fin 3, (S.base.metric t).inner x (f i) (f j) = delta3 i j)
    (I0 : Fin 4 → Fin 3) :
    S.base.rm04 t x (fun p : Fin 4 => f (I0 p)) =
      rm (fun i j : Fin 3 => S.ricciAt t x (vec2 (I := I) (f i) (f j)))
        (I0 0) (I0 1) (I0 2) (I0 3) := by
  classical
  have horth' : OrthonormalBasisAt (I := I) (S.base.metric t) x f := by
    intro i j
    simpa [OrthonormalBasisAt, delta3, delta3] using horth i j
  have hvec : (fun p : Fin 4 => f (I0 p)) =
      vec4 (I := I) (f (I0 0)) (f (I0 1)) (f (I0 2)) (f (I0 3)) := by
    funext p
    fin_cases p <;> rfl
  rw [hvec]
  have hkn := solution_rm04_kn_field (I := I) S t x hdim (f (I0 0)) (f (I0 1))
    (f (I0 2)) (f (I0 3))
  have hsc : S.scalar t x =
      sc (fun i j : Fin 3 => S.ricciAt t x (vec2 (I := I) (f i) (f j))) := by
    have h := scalar_eq_trace_ortho (I := I) S t x horth'
    unfold sc
    rw [h]
  rw [hkn]
  unfold rm
  simp only [horth, hsc, delta3]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompleteSpace E] [SigmaCompactSpace M]
  [T2Space M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma pullbackComponents_vec4
    (f : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (e : Fin 3 → TangentSpace I x) (P : Fin 3 → Fin 3 → ℝ)
    (hP : ∀ i j, P j i = f.repr (e i) j)
    (T : Tensor0SSpace 4 I x) (a b c d : Fin 3) :
    T (vec4 (e a) (e b) (e c) (e d)) =
      pullbackComponents P (fun J => T (fun p => f (J p))) (slots4 a b c d) := by
  have hv : vec4 (e a) (e b) (e c) (e d) = e ∘ slots4 a b c d := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
  exact pullbackComponents_of_basis P f e hP T _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma roughLapRm04_fixedFrame_pullback
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real)
    (e : Fin 3 → TangentSpace I x)
    (f : Module.Basis (Fin 3) Real (TangentSpace I x))
    (P : Fin 3 → Fin 3 → ℝ)
    (hP : ∀ i j : Fin 3, P j i = f.repr (e i) j)
    (horth : ∀ i j : Fin 3, (S.base.metric t).inner x (f i) (f j) = delta3 i j)
    (a b c d : Fin 3) :
    metricTraceFirstTwo0SAt (I := I) (S.base.metric t) (nablaKRm04Field (I := I) S t 2 x)
        (vec4 (I := I) (e a) (e b) (e c) (e d)) =
      ∑ I0 : Fin 4 → Fin 3,
        (∏ p : Fin 4, P (I0 p) (slots4 a b c d p)) *
          tensor0SComponent (metricTrace0S2TensorInBasis (I := I) f
            (identityInvMetric (Idx := Fin 3)) (nablaKRm04Field (I := I) S t 2 x))
            (fun i => f i) I0 := by
  classical
  let Tt : Tensor0SSpace 4 I x :=
    metricTrace0S2TensorInBasis (I := I) f (identityInvMetric (Idx := Fin 3))
      (nablaKRm04Field (I := I) S t 2 x)
  have hinv : MetricInverseInBasis (I := I) (S.base.metric t) x f
      (identityInvMetric (Idx := Fin 3)) := by
    exact DifferentialGeometry.Tensor0SBundle.metricInverseInBasis_of_orthonormal (I := I) (S.base.metric t) f horth
  have hconv : metricTraceFirstTwo0SAt (I := I) (S.base.metric t)
      (nablaKRm04Field (I := I) S t 2 x) (vec4 (I := I) (e a) (e b) (e c) (e d)) =
      Tt (vec4 (I := I) (e a) (e b) (e c) (e d)) := by
    rw [metricTrace0S2TensorInBasis_apply (I := I) f (identityInvMetric (Idx := Fin 3))
      (nablaKRm04Field (I := I) S t 2 x) (vec4 (I := I) (e a) (e b) (e c) (e d))]
    exact (metricTrace0S2InBasis_eq_metricTrace (I := I) (S.base.metric t) f
      (identityInvMetric (Idx := Fin 3)) hinv (nablaKRm04Field (I := I) S t 2 x)
      (vec4 (I := I) (e a) (e b) (e c) (e d))).symm
  rw [hconv]
  exact pullbackComponents_vec4 f e P hP Tt a b c d

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma rm04_pullbackComponents
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real)
    (hdim : Module.finrank Real (TangentSpace I x) = 3)
    (e : Fin 3 → TangentSpace I x)
    (f : Module.Basis (Fin 3) Real (TangentSpace I x))
    (P : Fin 3 → Fin 3 → ℝ)
    (hP : ∀ i j : Fin 3, P j i = f.repr (e i) j)
    (horth : ∀ i j : Fin 3, (S.base.metric t).inner x (f i) (f j) = delta3 i j)
    (a b c d : Fin 3) :
    S.base.rm04 t x (vec4 (e a) (e b) (e c) (e d)) =
      pullbackComponents P (fun J : Fin 4 → Fin 3 =>
        rm (fun i j => S.ricciAt t x (vec2 (f i) (f j))) (J 0) (J 1) (J 2) (J 3))
        (slots4 a b c d) := by
  rw [pullbackComponents_vec4 f e P hP]
  exact congrArg (fun A => pullbackComponents P A (slots4 a b c d))
    (funext (rm04Comp_ortho_eq_rm S t hdim f horth))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
lemma uhlenbeckBTensorInFrame_fixedFrame_pullback
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real)
    (hdim : Module.finrank Real (TangentSpace I x) = 3)
    (frame : Fin 3 → (y : M) → TangentSpace I y)
    (f : Module.Basis (Fin 3) Real (TangentSpace I x))
    (P : Fin 3 → Fin 3 → ℝ)
    (gInv : MatrixComp M (Fin 3))
    (hP : ∀ i j : Fin 3, P j i = f.repr (frame i x) j)
    (horth : ∀ i j : Fin 3, (S.base.metric t).inner x (f i) (f j) = delta3 i j)
    (hginv : ∀ i j : Fin 3, (∑ k : Fin 3, gInv (t : Real) x i k * (S.base.metric t).inner x (frame k x) (frame j x)) = delta3 i j)
    (a b c d : Fin 3) :
    uhlenbeckBTensorInFrame gInv
        (solutionRm04CompInFrame (I := I) S.base.rm04 frame) t x a b c d =
      ∑ I0 : Fin 4 → Fin 3,
        (∏ p : Fin 4, P (I0 p) (slots4 a b c d p)) *
          Bt (fun i j : Fin 3 => S.ricciAt t x (vec2 (I := I) (f i) (f j)))
            (I0 0) (I0 1) (I0 2) (I0 3) := by
  let e := fun i => frame i x
  classical
  let Rf : Fin 3 → Fin 3 → ℝ := fun i j => S.ricciAt t x (vec2 (I := I) (f i) (f j))
  let A (J : Fin 4 → Fin 3) := rm Rf (J 0) (J 1) (J 2) (J 3)
  have hg := fixedFrame_ginvP_eq_kd S t e f P (gInv t x) hP horth hginv
  have h := contract_pullbackComponents_four P (gInv t x) hg A A a b c d
  simp only [uhlenbeckBTensorInFrame, solutionRm04CompInFrame, rm04Comp]
  simp_rw [rm04_pullbackComponents S t hdim (fun i => frame i x) f P hP horth]
  exact h

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] in
private lemma riemann04RicciDriftInFrame_fixedFrame_pullback
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real)
    (hdim : Module.finrank Real (TangentSpace I x) = 3)
    (frame : Fin 3 → (y : M) → TangentSpace I y)
    (f : Module.Basis (Fin 3) Real (TangentSpace I x))
    (P : Fin 3 → Fin 3 → ℝ)
    (gInv : MatrixComp M (Fin 3))
    (hP : ∀ i j : Fin 3, P j i = f.repr (frame i x) j)
    (horth : ∀ i j : Fin 3, (S.base.metric t).inner x (f i) (f j) = delta3 i j)
    (hginv : ∀ i j : Fin 3, (∑ k : Fin 3, gInv (t : Real) x i k * (S.base.metric t).inner x (frame k x) (frame j x)) = delta3 i j)
    (a b c d : Fin 3) :
    riemann04RicciDriftInFrame
        (solutionRicciOneUpInFrame (I := I) S gInv frame)
        (solutionRm04CompInFrame (I := I) S.base.rm04 frame) t x a b c d =
      ∑ I0 : Fin 4 → Fin 3,
        (∏ p : Fin 4, P (I0 p) (slots4 a b c d p)) *
          drift (fun i j : Fin 3 => S.ricciAt t x (vec2 (I := I) (f i) (f j)))
            (I0 0) (I0 1) (I0 2) (I0 3) := by
  let e := fun i => frame i x
  classical
  let Rf : Fin 3 → Fin 3 → ℝ := fun i j => S.ricciAt t x (vec2 (I := I) (f i) (f j))
  have hRexp : ∀ (i j : Fin 3),
      S.ricciAt t x (vec2 (I := I) (e i) (e j)) =
        ∑ A : Fin 3, ∑ J : Fin 3, P A i * P J j * Rf A J := by
    intro i j
    have ht := pullbackComponents_of_basis P f e hP (S.ricciAt t x) (slots2 i j)
    rw [pullbackComponents_slots2] at ht
    have hv (v : Fin 3 → TangentSpace I x) (a b : Fin 3) :
        v ∘ slots2 a b = vec2 (v a) (v b) := by
      funext k
      fin_cases k <;> rfl
    simp_rw [hv] at ht
    exact ht
  let A (J : Fin 4 → Fin 3) := rm Rf (J 0) (J 1) (J 2) (J 3)
  have hg := fixedFrame_ginvP_eq_kd S t e f P (gInv t x) hP horth hginv
  have hs := contract_pullbackComponents_update P (gInv t x) hg Rf A (slots4 a b c d)
  have h0 (p : Fin 3) : Function.update (slots4 a b c d) 0 p = slots4 p b c d := by
    funext i
    fin_cases i <;> rfl
  have h1 (p : Fin 3) : Function.update (slots4 a b c d) 1 p = slots4 a p c d := by
    funext i
    fin_cases i <;> rfl
  have h2 (p : Fin 3) : Function.update (slots4 a b c d) 2 p = slots4 a b p d := by
    funext i
    fin_cases i <;> rfl
  have h3 (p : Fin 3) : Function.update (slots4 a b c d) 3 p = slots4 a b c p := by
    funext i
    fin_cases i <;> rfl
  have h := congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) (hs 0) (hs 1)) (hs 2)) (hs 3)
  simp only [h0, h1, h2, h3] at h
  simp only [riemann04RicciDriftInFrame, solutionRicciOneUpInFrame, ricciOneUpCompInFrame,
    ricciCompInFrame, solutionRm04CompInFrame, rm04Comp, Finset.sum_mul]
  dsimp only [e] at hRexp
  simp_rw [hRexp, rm04_pullbackComponents S t hdim (fun i => frame i x) f P hP horth]
  refine h.trans ?_
  simp only [pullbackComponents, A, Rf, drift, Function.update_self, Function.update_of_ne,
    Fin.isValue, Fin.reduceEq, ne_eq, not_false_eq_true, Finset.sum_add_distrib, mul_add]

end FixedFrame

open DifferentialGeometry.Dim3Reaction

private lemma sum_lin_comb (w A B1 B2 B3 B4 D : (Fin 4 → Fin 3) → ℝ) :
    (∑ J : Fin 4 → Fin 3, w J * A J)
        - 2 * ((∑ J : Fin 4 → Fin 3, w J * B1 J) - (∑ J : Fin 4 → Fin 3, w J * B2 J)
            + (∑ J : Fin 4 → Fin 3, w J * B3 J) - (∑ J : Fin 4 → Fin 3, w J * B4 J))
        - (∑ J : Fin 4 → Fin 3, w J * D J)
      = (∑ J : Fin 4 → Fin 3,
          w J * (A J + (-2 * (B1 J - B2 J + B3 J - B4 J) - D J))) := by
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_left_comm (w _) (-2 : ℝ), ← Finset.mul_sum]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem solutionRm04CompInFrame_fixed_frame_evolution
    (T : ℝ) (hT : 0 < T)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed 0 T hT.le))
    (hS : IsSolutionOn (I := I) S)
    (hdim : ∀ x : M, Module.finrank Real (TangentSpace I x) = 3)
    (basisAt : ∀ x : M, Module.Basis (Fin 3) Real (TangentSpace I x)) :
    Riemann04BTensorWithRicciDriftEvolutionInFrameOn
      (D := RealTimeInterval.closed 0 T hT.le)
      (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a))
      (fun t x a b c d =>
        metricTraceFirstTwo0SAt (I := I) (S.base.metric t) (nablaKRm04Field (I := I) S t 2 x)
          (vec4 (I := I) (basisAt x a) (basisAt x b) (basisAt x c) (basisAt x d)))
      (uhlenbeckBTensorInFrame (solutionInverseMetricComponents S basisAt)
        (solutionRm04CompInFrame (I := I) S.base.rm04 (fun a x => basisAt x a)))
      (solutionRicciOneUpInFrame (I := I) S (solutionInverseMetricComponents S basisAt)
        (fun a x => basisAt x a)) := by
  classical
  intro t x a b c d
  let D : RealTimeInterval := RealTimeInterval.closed 0 T hT.le
  rcases exists_orthonormalBasisAt (I := I) (S.base.metric (t : ℝ)) x (hdim x) with ⟨f, hf⟩
  let e : Fin 3 → TangentSpace I x := fun i => basisAt x i
  let P : Fin 3 → Fin 3 → ℝ := fun j i => f.repr (e i) j
  have hP : ∀ i j : Fin 3, P j i = f.repr (e i) j := by
    intro i j
    rfl
  have horth : ∀ i j : Fin 3, (S.base.metric (t : ℝ)).inner x (f i) (f j) = delta3 i j := by
    intro i j
    simpa [delta3, delta3] using hf i j
  let gInvAt : Fin 3 → Fin 3 → ℝ := fun i j =>
    solutionInverseMetricComponents S basisAt (t : ℝ) x i j
  have hginv : ∀ i j : Fin 3,
      (∑ k : Fin 3, gInvAt i k * (S.base.metric (t : ℝ)).inner x (e k) (e j)) = delta3 i j := by
    intro i j
    have h := solutionInverseMetricComponents_mul_metric (I := I) (M := M) S basisAt (t : ℝ) x i j
    simpa [gInvAt, e, metricCompInFrame, delta3] using h
  let Rf := fun i j : Fin 3 => S.ricciAt (t : ℝ) x (vec2 (I := I) (f i) (f j))
  let L (J : Fin 4 → Fin 3) := tensor0SComponent (I := I)
    (metricTrace0S2TensorInBasis (I := I) f (identityInvMetric (Idx := Fin 3))
      (nablaKRm04Field (I := I) S (t : ℝ) 2 x)) (fun i => f i) J
  let B (J : Fin 4 → Fin 3) := Bt Rf (J 0) (J 1) (J 2) (J 3)
  let U (J : Fin 4 → Fin 3) := drift Rf (J 0) (J 1) (J 2) (J 3)
  let G := solutionInverseMetricComponents S basisAt
  let X := solutionRm04CompInFrame (I := I) S.base.rm04 (fun i x => basisAt x i)
  let Bx := uhlenbeckBTensorInFrame G X (t : ℝ) x
  let s := slots4 a b c d
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  let τ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  let ρ : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 1 3
  have hb (i j k l : Fin 3) : Bx i j k l = pullbackComponents P B (slots4 i j k l) := by
    exact uhlenbeckBTensorInFrame_fixedFrame_pullback S (t : ℝ) (hdim x)
      (fun i x => basisAt x i) f P G
      hP horth hginv i j k l
  have hbσ : Bx a b d c = pullbackComponents P (fun J => B (J ∘ σ)) s := by
    rw [hb, ← pullbackComponents_permute, show s ∘ σ = slots4 a b d c from by
      funext i; fin_cases i <;> rfl]
  have hbτ : Bx a c b d = pullbackComponents P (fun J => B (J ∘ τ)) s := by
    rw [hb, ← pullbackComponents_permute, show s ∘ τ = slots4 a c b d from by
      funext i; fin_cases i <;> rfl]
  have hbρ : Bx a d b c = pullbackComponents P (fun J => B (J ∘ ρ)) s := by
    rw [hb, ← pullbackComponents_permute, show s ∘ ρ = slots4 a d b c from by
      funext i; fin_cases i <;> rfl]
  have hl : metricTraceFirstTwo0SAt (I := I) (S.base.metric (t : ℝ))
      (nablaKRm04Field (I := I) S (t : ℝ) 2 x) (vec4 (e a) (e b) (e c) (e d)) =
        pullbackComponents P L s :=
    roughLapRm04_fixedFrame_pullback S (t : ℝ) e f P hP horth a b c d
  have hu : riemann04RicciDriftInFrame (solutionRicciOneUpInFrame (I := I) S G
      (fun i x => basisAt x i)) X (t : ℝ) x a b c d = pullbackComponents P U s := by
    exact riemann04RicciDriftInFrame_fixedFrame_pullback S (t : ℝ) (hdim x)
      (fun i x => basisAt x i) f P G
      hP horth hginv a b c d
  have hx (r : ℝ) : X r x a b c d =
      pullbackComponents P (fun J => S.base.rm04 r x (fun i => f (J i))) s := by
    exact pullbackComponents_vec4 f e P hP (S.base.rm04 r x) a b c d
  change HasDerivWithinAt (fun r => X r x a b c d)
    (metricTraceFirstTwo0SAt (I := I) (S.base.metric (t : ℝ))
      (nablaKRm04Field (I := I) S (t : ℝ) 2 x) (vec4 (e a) (e b) (e c) (e d)) -
      2 * (Bx a b c d - Bx a b d c + Bx a c b d - Bx a d b c) -
      riemann04RicciDriftInFrame (solutionRicciOneUpInFrame (I := I) S G
        (fun i x => basisAt x i)) X (t : ℝ) x a b c d) D.carrier (t : ℝ)
  rw [hl, hu, hbσ, hbτ, hbρ, hb, funext hx]
  unfold pullbackComponents
  rw [sum_lin_comb (fun J => ∏ i, P (J i) (s i)) L B
    (fun J => B (J ∘ σ)) (fun J => B (J ∘ τ)) (fun J => B (J ∘ ρ)) U]
  apply HasDerivWithinAt.fun_sum
  intro J _
  have h := riemann_component_evolution_in_orthonormal_frame_of_solution
    (I := I) (M := M) S hS t hdim x f horth J
  exact h.const_mul _

end DifferentialGeometry.PDE.RicciFlow
