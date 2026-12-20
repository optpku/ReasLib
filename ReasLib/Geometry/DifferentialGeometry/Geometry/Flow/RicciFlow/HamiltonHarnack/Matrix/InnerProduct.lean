/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Matrix.Carrier
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Evolution.TimeDerivative

/-! # Heat operator on fiberwise pairings and norms -/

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

omit [CompleteSpace E] [FiniteDimensional Real E] [SigmaCompactSpace M] [T2Space M] in
private theorem tensor0SSpace_product_finAddFlip_two
    {x : M} (A B : Tensor0SSpace 2 I x) :
    (A.product B).domDomCongr (finAddFlip (m := 2) (n := 2)) =
      B.product A := by
  ext v
  rw [Tensor0SSpace.domDomCongr_apply,
    Tensor0SSpace.product_apply, Tensor0SSpace.product_apply]
  have hleft0 :
      (fun i => v ((finAddFlip (m := 2) (n := 2)) i)) ∘ Fin.castAdd 2 =
        vec2 (I := I) (v 2) (v 3) := by
    funext i
    fin_cases i <;> rfl
  have hleft1 :
      (fun i => v ((finAddFlip (m := 2) (n := 2)) i)) ∘ Fin.natAdd 2 =
        vec2 (I := I) (v 0) (v 1) := by
    funext i
    fin_cases i <;> rfl
  have hright0 : v ∘ Fin.castAdd 2 = vec2 (I := I) (v 0) (v 1) := by
    funext i
    fin_cases i <;> rfl
  have hright1 : v ∘ Fin.natAdd 2 = vec2 (I := I) (v 2) (v 3) := by
    funext i
    fin_cases i <;> rfl
  rw [hleft0, hleft1, hright0, hright1, mul_comm]

omit [CompleteSpace E] [FiniteDimensional Real E] [SigmaCompactSpace M] [T2Space M] in
private theorem tensor0SSpace_product_finAddFlip_one
    {x : M} (A B : Tensor0SSpace 1 I x) :
    (A.product B).domDomCongr (finAddFlip (m := 1) (n := 1)) =
      B.product A := by
  ext v
  rw [Tensor0SSpace.domDomCongr_apply,
    Tensor0SSpace.product_apply, Tensor0SSpace.product_apply]
  have hleft0 :
      (fun i => v ((finAddFlip (m := 1) (n := 1)) i)) ∘ Fin.castAdd 1 =
        (fun _ : Fin 1 => v 1) := by
    funext i
    fin_cases i
    rfl
  have hleft1 :
      (fun i => v ((finAddFlip (m := 1) (n := 1)) i)) ∘ Fin.natAdd 1 =
        (fun _ : Fin 1 => v 0) := by
    funext i
    fin_cases i
    rfl
  have hright0 : v ∘ Fin.castAdd 1 = (fun _ : Fin 1 => v 0) := by
    funext i
    fin_cases i
    rfl
  have hright1 : v ∘ Fin.natAdd 1 = (fun _ : Fin 1 => v 1) := by
    funext i
    fin_cases i
    rfl
  rw [hleft0, hleft1, hright0, hright1, mul_comm]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem inner0S_product_comm_two_of_finAddFlip
    {x : M} {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv : MetricInverseInBasis (I := I) g x basis
      (identityInvMetric (Idx := Idx)))
    (T : Tensor0SSpace 4 I x) (A B : Tensor0SSpace 2 I x)
    (hT : T.domDomCongr (finAddFlip (m := 2) (n := 2)) = T) :
    inner0S (I := I) g x 4 T (A.product B) =
      inner0S (I := I) g x 4 T (B.product A) := by
  have h := DifferentialGeometry.Tensor0SBundle.inner0S_domDomCongr
    (I := I) g x basis hinv (finAddFlip (m := 2) (n := 2))
      T (A.product B)
  rw [hT, tensor0SSpace_product_finAddFlip_two] at h
  exact h.symm

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem HamiltonHarnack.inner0S_product_comm_one_of_finAddFlip
    {x : M} {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (g : SmoothRiemannianMetric I M)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (hinv : MetricInverseInBasis (I := I) g x basis
      (identityInvMetric (Idx := Idx)))
    (T : Tensor0SSpace 2 I x) (A B : Tensor0SSpace 1 I x)
    (hT : T.domDomCongr (finAddFlip (m := 1) (n := 1)) = T) :
    inner0S (I := I) g x 2 T (A.product B) =
      inner0S (I := I) g x 2 T (B.product A) := by
  have h := DifferentialGeometry.Tensor0SBundle.inner0S_domDomCongr
    (I := I) g x basis hinv (finAddFlip (m := 1) (n := 1))
      T (A.product B)
  rw [hT, tensor0SSpace_product_finAddFlip_one] at h
  exact h.symm

omit [SigmaCompactSpace M] in
theorem HamiltonHarnack.hamiltonKField_nabla_realizes
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) :
    TotalNabla0SRealizes 4 (S.family.connection t)
      (hamiltonKField (I := I) S t)
      (Tensor0SField.domDomCongr ∞ (frontExtendEquiv curvatureSlotSwap)
        (nablaRm04Field (I := I) S t)) := by
  exact totalNabla0SRealizes_domDomCongr
    (I := I) (S.family.connection t) curvatureSlotSwap
      (S.base.rm04 t) (nablaRm04Field (I := I) S t)
      (nablaRm04Field_realizes (I := I) S t)

omit [SigmaCompactSpace M] in
theorem HamiltonHarnack.hamiltonKField_nabla2_realizes
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) :
    TotalNabla0SRealizes 5 (S.family.connection t)
      (Tensor0SField.domDomCongr ∞ (frontExtendEquiv curvatureSlotSwap)
        (nablaRm04Field (I := I) S t))
      (Tensor0SField.domDomCongr ∞
        (frontExtendEquiv (frontExtendEquiv curvatureSlotSwap))
        (nablaKRm04Field (I := I) S t 2)) := by
  have hbase : TotalNabla0SRealizes 5 (S.family.connection t)
      (nablaRm04Field (I := I) S t)
      (nablaKRm04Field (I := I) S t 2) := by
    simpa [nablaRm04Field, nablaKRm04Field] using
      (nablaKRm04Field_realizes (I := I) S t 1)
  exact totalNabla0SRealizes_domDomCongr
    (I := I) (S.family.connection t) (frontExtendEquiv curvatureSlotSwap)
      (nablaRm04Field (I := I) S t)
      (nablaKRm04Field (I := I) S t 2) hbase

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem HamiltonHarnack.hamiltonBlock_scalar_row_sum
    {G : MetricConnectionFamily (I := I) (M := M) Real}
    {t : Real} {x : M}
    (qK qP qM : Real → M → Real)
    (aK aP aM : Real)
    (hKtime : HasDerivAt (fun r : Real => qK r x)
      (deriv (fun r : Real => qK r x) t) t)
    (hPtime : HasDerivAt (fun r : Real => qP r x)
      (deriv (fun r : Real => qP r x) t) t)
    (hMtime : HasDerivAt (fun r : Real => qM r x)
      (deriv (fun r : Real => qM r x) t) t)
    (hKSmooth : ContMDiff I 𝓘(Real, Real) ∞ (qK t))
    (hPSmooth : ContMDiff I 𝓘(Real, Real) ∞ (qP t))
    (hMSmooth : ContMDiff I 𝓘(Real, Real) ∞ (qM t))
    (hKheat : deriv (fun r : Real => qK r x) t -
      laplacianAt (I := I) G t (qK t) x = aK)
    (hPheat : deriv (fun r : Real => qP r x) t -
      laplacianAt (I := I) G t (qP t) x = aP)
    (hMheat : deriv (fun r : Real => qM r x) t -
      laplacianAt (I := I) G t (qM t) x = aM) :
    let q := fun r y => qK r y + 2 * qP r y + qM r y
    HasDerivAt (fun r : Real => q r x) (deriv (fun r : Real => q r x) t) t ∧
      deriv (fun r : Real => q r x) t -
          laplacianAt (I := I) G t (q t) x =
        aK + 2 * aP + aM := by
  dsimp only
  let q := fun r y => qK r y + 2 * qP r y + qM r y
  have htimeRaw := (hKtime.add (hPtime.const_mul 2)).add hMtime
  have htime' : HasDerivAt (fun r : Real => q r x)
      (deriv (fun r : Real => qK r x) t +
        2 * deriv (fun r : Real => qP r x) t +
          deriv (fun r : Real => qM r x) t) t := by
    have hfun :
        ((fun r : Real => qK r x) + fun r : Real => 2 * qP r x) +
            (fun r : Real => qM r x) =
          fun r : Real => q r x := by
      rfl
    rw [hfun] at htimeRaw
    exact htimeRaw
  have htime : HasDerivAt (fun r : Real => q r x)
      (deriv (fun r : Real => q r x) t) t :=
    htime'.congr_deriv htime'.deriv.symm
  refine ⟨htime, ?_⟩
  have hPScaledSmooth : ContMDiff I 𝓘(Real, Real) ∞
      (fun y : M => 2 * qP t y) := by
    exact (contMDiff_const : ContMDiff I _ ∞
      (fun _ : M => (2 : Real))).mul hPSmooth
  have hlapP := laplacianAt_smul (I := I) G t 2
    (hPSmooth.mdifferentiable (by simp))
    (gradientFun_mdiffAt (I := I) (G.metric t) hPSmooth x)
  have hlapKP := laplacianAt_add (I := I) G t
    (hKSmooth.mdifferentiable (by simp))
    (hPScaledSmooth.mdifferentiable (by simp))
    (gradientFun_mdiffAt (I := I) (G.metric t) hKSmooth x)
    (gradientFun_mdiffAt (I := I) (G.metric t) hPScaledSmooth x)
  have hKPSmooth : ContMDiff I 𝓘(Real, Real) ∞
      (fun y : M => qK t y + 2 * qP t y) :=
    hKSmooth.add hPScaledSmooth
  have hlapQ := laplacianAt_add (I := I) G t
    (hKPSmooth.mdifferentiable (by simp))
    (hMSmooth.mdifferentiable (by simp))
    (gradientFun_mdiffAt (I := I) (G.metric t) hKPSmooth x)
    (gradientFun_mdiffAt (I := I) (G.metric t) hMSmooth x)
  have hlap : laplacianAt (I := I) G t (q t) x =
      laplacianAt (I := I) G t (qK t) x +
        2 * laplacianAt (I := I) G t (qP t) x +
          laplacianAt (I := I) G t (qM t) x := by
    rw [show q t = fun y : M =>
      (qK t y + 2 * qP t y) + qM t y by rfl, hlapQ]
    rw [hlapKP]
    have hlapP' : laplacianAt (I := I) G t
        (fun y : M => 2 * qP t y) x =
          2 * laplacianAt (I := I) G t (qP t) x := by
      change laplacianAt (I := I) G t
          (fun y : M => 2 * qP t y) x = _ at hlapP
      exact hlapP
    rw [hlapP']
  rw [htime'.deriv, hlap]
  linear_combination hKheat + 2 * hPheat + hMheat

omit [SigmaCompactSpace M] in
theorem HamiltonHarnack.hamiltonKField_nabla_curry_finAddFlip
    {D : RealTimeInterval} {n : Nat}
    (S : SolutionOn (I := I) (M := M) D) (t : Real) (x : M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      (S.base.metric t).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (e : Fin n) :
    let nablaK := Tensor0SField.domDomCongr ∞
      (frontExtendEquiv curvatureSlotSwap) (nablaRm04Field (I := I) S t)
    (tensor0SCurry (I := I) (M := M) 4 x (nablaK x) (basis e)).domDomCongr
        (finAddFlip (m := 2) (n := 2)) =
      tensor0SCurry (I := I) (M := M) 4 x (nablaK x) (basis e) := by
  dsimp only
  have hSymm := (hamilton_bianchi_trace_components_of_solution
    (I := I) S t x basis horth).2.1
  ext v
  rw [Tensor0SSpace.domDomCongr_apply, tensor0S_curry_apply_cons,
    Tensor0SField.domDomCongr_apply, Tensor0SSpace.domDomCongr_apply,
    tensor0S_curry_apply_cons, Tensor0SSpace.domDomCongr_apply]
  have hleft :
      (fun i => (Fin.cons (basis e)
        (fun j => v ((finAddFlip (m := 2) (n := 2)) j)) :
          Fin 5 → TangentSpace I x)
          ((frontExtendEquiv curvatureSlotSwap) i)) =
        vec5 (I := I) (basis e) (v 2) (v 3) (v 1) (v 0) := by
    funext i
    fin_cases i <;> rfl
  have hright :
      (fun i => (Fin.cons (basis e) v : Fin 5 → TangentSpace I x)
        ((frontExtendEquiv curvatureSlotSwap) i)) =
        vec5 (I := I) (basis e) (v 0) (v 1) (v 3) (v 2) := by
    funext i
    fin_cases i <;> rfl
  rw [hleft, hright]
  calc
    nablaRm04Field (I := I) S t x
        (vec5 (I := I) (basis e) (v 2) (v 3) (v 1) (v 0)) =
      nablaRm04Field (I := I) S t x
        (vec5 (I := I) (basis e) (v 1) (v 0) (v 2) (v 3)) :=
      hSymm.2.2 (basis e) (v 2) (v 3) (v 1) (v 0)
    _ = -nablaRm04Field (I := I) S t x
        (vec5 (I := I) (basis e) (v 0) (v 1) (v 2) (v 3)) :=
      hSymm.2.1 (basis e) (v 0) (v 1) (v 2) (v 3)
    _ = nablaRm04Field (I := I) S t x
        (vec5 (I := I) (basis e) (v 0) (v 1) (v 3) (v 2)) := by
      rw [hSymm.1 (basis e) (v 0) (v 1) (v 2) (v 3)]
      ring

omit [SigmaCompactSpace M] in
theorem HamiltonHarnack.hamiltonMOriginField_finAddFlip
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (clock : HarnackClock) (ht : clock.time ∈ D.regular) (x : M) :
    (hamiltonMOriginField (I := I) clock.origin clock.time
        (S.base.metric clock.time) x).domDomCongr
        (finAddFlip (m := 1) (n := 1)) =
      hamiltonMOriginField (I := I) clock.origin clock.time
        (S.base.metric clock.time) x := by
  ext v
  rw [Tensor0SSpace.domDomCongr_apply]
  have hM := hamiltonMAt_symm
    (I := I) S clock ht x (v 1) (v 0)
  have hfield := hamiltonMOriginField_eq_hamiltonMAt (I := I) S hS clock ht x
  change hamiltonMOriginField (I := I) clock.origin clock.time (S.base.metric clock.time) x
      (fun i => v ((finAddFlip (m := 1) (n := 1)) i)) =
    hamiltonMOriginField (I := I) clock.origin clock.time (S.base.metric clock.time) x v
  rw [hfield]
  have hleft :
      (fun i => v ((finAddFlip (m := 1) (n := 1)) i)) =
        vec2 (I := I) (v 1) (v 0) := by
    funext i
    fin_cases i <;> rfl
  have hright : v = vec2 (I := I) (v 0) (v 1) := by
    funext i
    fin_cases i <;> rfl
  rw [hleft, hright]
  exact hM

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
def HamiltonHarnack.inner0SSquareFixedHeatAt
    {Idx : Type*} [Fintype Idx]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (t : Real) (x : M) {s : Nat}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (fixedHeatT : Tensor0SSpace (s + s) I x)
    (nablaT : Tensor0SSpace (s + s + 1) I x)
    (T : Tensor0SSpace (s + s) I x)
    (nablaA : Tensor0SSpace (s + 1) I x)
    (A : Tensor0SSpace s I x) : Real :=
  inner0S (I := I) (G.metric t) x (s + s) fixedHeatT (A.product A) -
    4 * ∑ e : Idx,
      inner0S (I := I) (G.metric t) x (s + s)
        (tensor0SCurry (I := I) (M := M) (s + s) x nablaT (basis e))
        ((tensor0SCurry (I := I) (M := M) s x nablaA (basis e)).product A) -
    2 * ∑ e : Idx,
      inner0S (I := I) (G.metric t) x (s + s) T
        ((tensor0SCurry (I := I) (M := M) s x nablaA (basis e)).product
          (tensor0SCurry (I := I) (M := M) s x nablaA (basis e)))

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
def HamiltonHarnack.inner0SProductFixedHeatAt
    {Idx : Type*} [Fintype Idx]
    (G : MetricConnectionFamily (I := I) (M := M) Real)
    (t : Real) (x : M) {p q : Nat}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (fixedHeatT : Tensor0SSpace (p + q) I x)
    (T : Tensor0SSpace (p + q) I x)
    (nablaT : Tensor0SSpace (p + q + 1) I x)
    (fixedHeatA : Tensor0SSpace p I x)
    (A : Tensor0SSpace p I x) (nablaA : Tensor0SSpace (p + 1) I x)
    (fixedHeatB : Tensor0SSpace q I x)
    (B : Tensor0SSpace q I x) (nablaB : Tensor0SSpace (q + 1) I x) : Real :=
  inner0S (I := I) (G.metric t) x (p + q) fixedHeatT (A.product B) +
    inner0S (I := I) (G.metric t) x (p + q) T (fixedHeatA.product B) +
    inner0S (I := I) (G.metric t) x (p + q) T (A.product fixedHeatB) -
    2 * ∑ e : Idx,
      inner0S (I := I) (G.metric t) x (p + q)
        (tensor0SCurry (I := I) (M := M) (p + q) x nablaT (basis e))
        ((tensor0SCurry (I := I) (M := M) p x nablaA (basis e)).product B +
          A.product (tensor0SCurry (I := I) (M := M) q x nablaB (basis e))) -
    2 * ∑ e : Idx,
      inner0S (I := I) (G.metric t) x (p + q) T
        ((tensor0SCurry (I := I) (M := M) p x nablaA (basis e)).product
          (tensor0SCurry (I := I) (M := M) q x nablaB (basis e)))

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
private theorem tensor0SFieldProduct_apply_eq_product
    {p q : Nat}
    (A : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ p)
    (B : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ q)
    (x : M) :
    tensor0SFieldProduct ∞ A B x = (A x).product (B x) := by
  ext v
  rw [tensor0SField_product_apply, Tensor0SSpace.product_apply]

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem HamiltonHarnack.inner0S_product_contMDiff
    {p q : Nat}
    (g : SmoothRiemannianMetric I M)
    (T : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ (p + q))
    (A : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ p)
    (B : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ q) :
    ContMDiff I 𝓘(Real, Real) ∞ (fun y : M =>
      inner0S (I := I) g y (p + q) (T y) ((A y).product (B y))) := by
  have heq :
      (fun y : M => inner0S (I := I) g y (p + q)
        (T y) ((A y).product (B y))) =
        fun y : M => inner0S (I := I) g y (p + q) (T y)
          (tensor0SFieldProduct ∞ A B y) := by
    funext y
    rw [tensor0SFieldProduct_apply_eq_product (I := I)]
  rw [heq]
  exact inner0S_contMDiff (I := I) g T (tensor0SFieldProduct ∞ A B)

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem HamiltonHarnack.inner0S_product_time_deriv_sub_laplacianAt_of_fixed_heats
    {p q : Nat} {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {G : MetricConnectionFamily (I := I) (M := M) Real}
    {t : Real} {x : M}
    (Q : Tensor0SSpace 2 I x)
    (L : TangentSpace I x →L[Real] TangentSpace I x)
    (T : Real → Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ (p + q))
    (nablaT : Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ (p + q + 1))
    (nabla2T : Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ (p + q + 2))
    (A : Real → Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ p)
    (nablaA : Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ (p + 1))
    (nabla2A : Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ (p + 2))
    (B : Real → Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ q)
    (nablaB : Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ (q + 1))
    (nabla2B : Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ (q + 2))
    (Tdot : Tensor0SSpace (p + q) I x)
    (Adot : Tensor0SSpace p I x) (Bdot : Tensor0SSpace q I x)
    (fixedHeatT : Tensor0SSpace (p + q) I x)
    (fixedHeatA : Tensor0SSpace p I x) (fixedHeatB : Tensor0SSpace q I x)
    (hQ : ∀ X Y : TangentSpace I x,
      Q (vec2 (I := I) X Y) = Q (vec2 (I := I) Y X))
    (hL : ∀ X Y : TangentSpace I x,
      (G.metric t).inner x (L X) Y = Q (vec2 (I := I) X Y))
    (hg : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : Real => (G.metric r).inner x X Y)
        ((-2 : Real) * Q (vec2 (I := I) X Y)) t)
    (hTtime : ∀ v : Fin (p + q) → TangentSpace I x,
      HasDerivAt (fun r : Real => T r x v) (Tdot v) t)
    (hAtime : ∀ v : Fin p → TangentSpace I x,
      HasDerivAt (fun r : Real => A r x v) (Adot v) t)
    (hBtime : ∀ v : Fin q → TangentSpace I x,
      HasDerivAt (fun r : Real => B r x v) (Bdot v) t)
    (hTfirst : TotalNabla0SRealizes (p + q) (G.connection t) (T t) nablaT)
    (hTsecond : TotalNabla0SRealizes (p + q + 1)
      (G.connection t) nablaT nabla2T)
    (hAfirst : TotalNabla0SRealizes p (G.connection t) (A t) nablaA)
    (hAsecond : TotalNabla0SRealizes (p + 1)
      (G.connection t) nablaA nabla2A)
    (hBfirst : TotalNabla0SRealizes q (G.connection t) (B t) nablaB)
    (hBsecond : TotalNabla0SRealizes (q + 1)
      (G.connection t) nablaB nabla2B)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (G.connection t) (∞ : WithTop ℕ∞))
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j,
      (G.metric t).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (hTheat : Tdot - metricTrace0S2TensorInBasis (I := I) basis
        (identityInvMetric (Idx := Idx)) (nabla2T x) +
      covariantEndomorphismAction0S (I := I) (T t x) L = fixedHeatT)
    (hAheat : Adot - metricTrace0S2TensorInBasis (I := I) basis
        (identityInvMetric (Idx := Idx)) (nabla2A x) +
      covariantEndomorphismAction0S (I := I) (A t x) L = fixedHeatA)
    (hBheat : Bdot - metricTrace0S2TensorInBasis (I := I) basis
        (identityInvMetric (Idx := Idx)) (nabla2B x) +
      covariantEndomorphismAction0S (I := I) (B t x) L = fixedHeatB) :
    ∃ d : Real,
      HasDerivAt (fun r : Real => inner0S (I := I) (G.metric r) x (p + q)
        (T r x) ((A r x).product (B r x))) d t ∧
      d - laplacianAt (I := I) G t (fun y =>
        inner0S (I := I) (G.metric t) y (p + q)
          (T t y) ((A t y).product (B t y))) x =
        inner0SProductFixedHeatAt (I := I) G t x basis fixedHeatT
          (T t x) (nablaT x) fixedHeatA (A t x) (nablaA x)
          fixedHeatB (B t x) (nablaB x) := by
  obtain ⟨htime, hevolution⟩ :=
    inner0S_product_time_deriv_sub_laplacianAt_eq_fixed_metric_orthonormal
      (I := I) (G := G) (t := t) (x := x)
      Q L T nablaT nabla2T A nablaA nabla2A B nablaB nabla2B
      Tdot Adot Bdot hQ hL hg hTtime hAtime hBtime hTfirst hTsecond
      hAfirst hAsecond hBfirst hBsecond hcov basis horth
  rw [hTheat, hAheat, hBheat] at hevolution
  refine ⟨_, htime, ?_⟩
  unfold inner0SProductFixedHeatAt
  exact hevolution

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem HamiltonHarnack.inner0S_square_time_deriv_sub_laplacianAt_of_fixed_heat_zero
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {G : MetricConnectionFamily (I := I) (M := M) Real}
    {t : Real} {x : M} {s : Nat}
    (Q : Tensor0SSpace 2 I x)
    (L : TangentSpace I x →L[Real] TangentSpace I x)
    (T : Real →
      Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ (s + s))
    (nablaT : Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ (s + s + 1))
    (nabla2T : Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ (s + s + 2))
    (A : Real →
      Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ s)
    (nablaA : Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ (s + 1))
    (nabla2A : Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ (s + 2))
    (Tdot : Tensor0SSpace (s + s) I x)
    (Adot : Tensor0SSpace s I x)
    (fixedHeatT : Tensor0SSpace (s + s) I x)
    (hQ : ∀ X Y : TangentSpace I x,
      Q (vec2 (I := I) X Y) = Q (vec2 (I := I) Y X))
    (hL : ∀ X Y : TangentSpace I x,
      (G.metric t).inner x (L X) Y = Q (vec2 (I := I) X Y))
    (hg : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : Real => (G.metric r).inner x X Y)
        ((-2 : Real) * Q (vec2 (I := I) X Y)) t)
    (hTtime : ∀ v : Fin (s + s) → TangentSpace I x,
      HasDerivAt (fun r : Real => T r x v) (Tdot v) t)
    (hAtime : ∀ v : Fin s → TangentSpace I x,
      HasDerivAt (fun r : Real => A r x v) (Adot v) t)
    (hTfirst : TotalNabla0SRealizes (s + s) (G.connection t) (T t) nablaT)
    (hTsecond : TotalNabla0SRealizes (s + s + 1)
      (G.connection t) nablaT nabla2T)
    (hAfirst : TotalNabla0SRealizes s (G.connection t) (A t) nablaA)
    (hAsecond : TotalNabla0SRealizes (s + 1)
      (G.connection t) nablaA nabla2A)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (G.connection t) (∞ : WithTop ℕ∞))
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j,
      (G.metric t).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (hAheat : Adot - metricTrace0S2TensorInBasis (I := I) basis
        (identityInvMetric (Idx := Idx)) (nabla2A x) +
      covariantEndomorphismAction0S (I := I) (A t x) L = 0)
    (hTheat : Tdot - metricTrace0S2TensorInBasis (I := I) basis
        (identityInvMetric (Idx := Idx)) (nabla2T x) +
      covariantEndomorphismAction0S (I := I) (T t x) L = fixedHeatT)
    (hTflip : ∀ e : Idx,
      (tensor0SCurry (I := I) (M := M) (s + s) x (nablaT x) (basis e)).domDomCongr
          (finAddFlip (m := s) (n := s)) =
        tensor0SCurry (I := I) (M := M) (s + s) x (nablaT x) (basis e)) :
    ∃ d : Real,
      HasDerivAt (fun r : Real =>
        inner0S (I := I) (G.metric r) x (s + s)
          (T r x) ((A r x).product (A r x))) d t ∧
        d - laplacianAt (I := I) G t (fun y =>
          inner0S (I := I) (G.metric t) y (s + s)
            (T t y) ((A t y).product (A t y))) x =
          inner0SSquareFixedHeatAt (I := I) G t x basis fixedHeatT
            (nablaT x) (T t x) (nablaA x) (A t x) := by
  obtain ⟨htime, hevolution⟩ :=
    inner0S_product_time_deriv_sub_laplacianAt_eq_fixed_metric_orthonormal
      (I := I) (G := G) (t := t) (x := x)
      Q L T nablaT nabla2T A nablaA nabla2A A nablaA nabla2A
      Tdot Adot Adot hQ hL hg hTtime hAtime hAtime
      hTfirst hTsecond hAfirst hAsecond hAfirst hAsecond hcov basis horth
  rw [hAheat, hTheat] at hevolution
  have hzeroProductLeft :
      (0 : Tensor0SSpace s I x).product (A t x) = 0 := by
    ext v
    simp [Tensor0SSpace.product_apply]
  have hzeroProductRight :
      (A t x).product (0 : Tensor0SSpace s I x) = 0 := by
    ext v
    simp [Tensor0SSpace.product_apply]
  have hinnerZero (C : Tensor0SSpace (s + s) I x) :
      inner0S (I := I) (G.metric t) x (s + s) C 0 = 0 := by
    simp [inner0S, MetricFiberData.inner]
  rw [hzeroProductLeft, hzeroProductRight] at hevolution
  simp only [hinnerZero, add_zero] at hevolution
  have hinv := metricInverseInBasis_of_orthonormal
    (I := I) (G.metric t) basis horth
  have hcomm : ∀ e : Idx,
      inner0S (I := I) (G.metric t) x (s + s)
          (tensor0SCurry (I := I) (M := M) (s + s) x
            (nablaT x) (basis e))
          ((A t x).product
            (tensor0SCurry (I := I) (M := M) s x (nablaA x) (basis e))) =
        inner0S (I := I) (G.metric t) x (s + s)
          (tensor0SCurry (I := I) (M := M) (s + s) x
            (nablaT x) (basis e))
          ((tensor0SCurry (I := I) (M := M) s x
            (nablaA x) (basis e)).product (A t x)) := by
    intro e
    have h := DifferentialGeometry.Tensor0SBundle.inner0S_domDomCongr
      (I := I) (G.metric t) x basis hinv (finAddFlip (m := s) (n := s))
      (tensor0SCurry (I := I) (M := M) (s + s) x (nablaT x) (basis e))
      ((tensor0SCurry (I := I) (M := M) s x
        (nablaA x) (basis e)).product (A t x))
    rw [hTflip e] at h
    have hproduct :
        ((tensor0SCurry (I := I) (M := M) s x
            (nablaA x) (basis e)).product (A t x)).domDomCongr
            (finAddFlip (m := s) (n := s)) =
          (A t x).product
            (tensor0SCurry (I := I) (M := M) s x (nablaA x) (basis e)) := by
      ext v
      simp only [Tensor0SSpace.domDomCongr_apply, Tensor0SSpace.product_apply]
      have hleft0 :
          (fun i => v ((finAddFlip (m := s) (n := s)) i)) ∘ Fin.castAdd s =
            v ∘ Fin.natAdd s := by
        funext i
        simp only [Function.comp_apply, finAddFlip_apply_castAdd]
      have hleft1 :
          (fun i => v ((finAddFlip (m := s) (n := s)) i)) ∘ Fin.natAdd s =
            v ∘ Fin.castAdd s := by
        funext i
        simp only [Function.comp_apply, finAddFlip_apply_natAdd]
      rw [hleft0, hleft1, mul_comm]
    rw [hproduct] at h
    exact h
  rw [inner0S_add_right] at htime
  simp_rw [inner0S_add_right, hcomm] at hevolution
  rw [Finset.sum_add_distrib] at hevolution
  refine ⟨_, htime, ?_⟩
  unfold inner0SSquareFixedHeatAt
  linear_combination hevolution

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem HamiltonHarnack.normSq0S_time_deriv_sub_laplacianAt_of_fixed_heat
    {s : Nat} {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {G : MetricConnectionFamily (I := I) (M := M) Real}
    {t : Real} {x : M}
    (Q : Tensor0SSpace 2 I x)
    (L : TangentSpace I x →L[Real] TangentSpace I x)
    (A : Real → Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ s)
    (nablaA : Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ (s + 1))
    (nabla2A : Tensor0SField (E := E) (H := H)
      (I := I) (M := M) ∞ (s + 2))
    (Adot fixedHeat : Tensor0SSpace s I x)
    (hQ : ∀ X Y : TangentSpace I x,
      Q (fun a : Fin 2 => if a = 0 then X else Y) =
        Q (fun a : Fin 2 => if a = 0 then Y else X))
    (hL : ∀ X Y : TangentSpace I x,
      (G.metric t).inner x (L X) Y =
        Q (fun a : Fin 2 => if a = 0 then X else Y))
    (hg : ∀ X Y : TangentSpace I x,
      HasDerivAt (fun r : Real => (G.metric r).inner x X Y)
        ((-2 : Real) * Q (vec2 (I := I) X Y)) t)
    (hAt : ∀ v : Fin s → TangentSpace I x,
      HasDerivAt (fun r : Real => A r x v) (Adot v) t)
    (hA : TotalNabla0SRealizes s (G.connection t) (A t) nablaA)
    (h2A : TotalNabla0SRealizes (s + 1) (G.connection t) nablaA nabla2A)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (G.connection t) (∞ : WithTop ℕ∞))
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (horth : ∀ i j,
      (G.metric t).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0)
    (hheat : Adot - metricTrace0S2TensorInBasis (I := I) basis
        (identityInvMetric (Idx := Idx)) (nabla2A x) +
      covariantEndomorphismAction0S (I := I) (A t x) L = fixedHeat) :
    ∃ d : Real,
      HasDerivAt
        (fun r : Real => normSq0S (I := I) (G.metric r) x s (A r x)) d t ∧
      d - laplacianAt (I := I) G t
          (fun y : M => normSq0S (I := I) (G.metric t) y s (A t y)) x =
        2 * inner0S (I := I) (G.metric t) x s fixedHeat (A t x) -
          2 * ∑ e : Idx,
            inner0S (I := I) (G.metric t) x s
              (tensor0SCurry (I := I) (M := M) s x (nablaA x) (basis e))
              (tensor0SCurry (I := I) (M := M) s x (nablaA x) (basis e)) := by
  obtain ⟨htime, hevolution⟩ :=
    inner0S_time_deriv_sub_laplacianAt_eq_fixed_metric_orthonormal
      (I := I) (G := G) (t := t) (x := x) Q L A nablaA nabla2A
        A nablaA nabla2A Adot Adot hQ hL hg hAt hAt hA h2A hA h2A
        hcov basis horth
  rw [hheat] at hevolution
  have hsymm : inner0S (I := I) (G.metric t) x s (A t x) fixedHeat =
      inner0S (I := I) (G.metric t) x s fixedHeat (A t x) :=
    inner0S_symm (I := I) (G.metric t) x (A t x) fixedHeat
  let d := metricVariationPairing0S (I := I) (G.metric t) x s Q (A t x) (A t x) +
    inner0S (I := I) (G.metric t) x s Adot (A t x) +
      inner0S (I := I) (G.metric t) x s (A t x) Adot
  refine ⟨d, ?_, ?_⟩
  · simpa only [normSq0S_eq_inner, d] using htime
  · simp only [normSq0S_eq_inner, d]
    rw [hevolution, hsymm]
    ring

omit [CompleteSpace E] [SigmaCompactSpace M] [T2Space M] in
theorem HamiltonHarnack.sum_inner0S_curry_three_eq_sum_sq_orthonormal
    {x : M} {n : Nat}
    (g : SmoothRiemannianMetric I M)
    (basis : Module.Basis (Fin n) Real (TangentSpace I x))
    (horth : ∀ i j,
      g.inner x (basis i) (basis j) = if i = j then (1 : Real) else 0)
    (A : Tensor0SSpace 3 I x)
    (C : Fin n → Fin n → Fin n → Real)
    (hC : ∀ e a b,
      A (vec3 (I := I) (basis e) (basis a) (basis b)) = C e a b) :
    (∑ e : Fin n,
      inner0S (I := I) g x 2
        (tensor0SCurry (I := I) (M := M) 2 x A (basis e))
        (tensor0SCurry (I := I) (M := M) 2 x A (basis e))) =
      ∑ e : Fin n, ∑ a : Fin n, ∑ b : Fin n, (C e a b) ^ 2 := by
  have hinv := metricInverseInBasis_of_orthonormal (I := I) g basis horth
  simp_rw [← normSq0S_eq_inner]
  rw [normSq0S_curry_sum (I := I) g x 2 basis hinv A,
    normSq0S_three_identity_eq_sum (I := I) g x basis hinv A]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  rw [component0S_apply]
  exact (congrArg A (by
    funext i
    fin_cases i <;> rfl)).trans (hC e a b)

end DifferentialGeometry.PDE.RicciFlow
