/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Matrix.Bounds
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Matrix.NullVector
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Matrix.Perturbation
import ReasLib.Geometry.Manifold.ContMDiff.Extension

/-! # Strict lower support at a null vector -/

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

omit [FiniteDimensional Real E] in
private def tensor0SOneFormToStrongDual {x : M}
    (W : Tensor0SSpace 1 I x) : StrongDual Real (TangentSpace I x) :=
  (continuousMultilinearCurryFin0 Real (TangentSpace I x) Real).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (W.curryMid 0)

omit [FiniteDimensional Real E] [CompleteSpace E] [SigmaCompactSpace M]
    [T2Space M] in
private theorem tensor0SOneFormToStrongDual_apply {x : M}
    (W : Tensor0SSpace 1 I x) (X : TangentSpace I x) :
    tensor0SOneFormToStrongDual (I := I) W X =
      W (fun _ : Fin 1 => X) := by
  change W (Fin.insertNth 0 X 0) = W (fun _ : Fin 1 => X)
  congr 1
  funext i
  fin_cases i
  rfl

omit [SigmaCompactSpace M] in
private theorem hamilton_perturbed_test_scalar_contMDiff
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (origin r : Real)
    (U : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
    (W : Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1)
    (a psi : Real) (h : M → Real)
    (hh : ContMDiff I 𝓘(Real, Real) ∞ h) :
    ContMDiff I 𝓘(Real, Real) ∞ (fun y : M =>
      inner0S (I := I) (S.base.metric r) y 4
          (Tensor0SField.domDomCongr ∞ curvatureSlotSwap
            (S.base.rm04 r) y)
          ((U y).product (U y)) +
        2 * inner0S (I := I) (S.base.metric r) y 3
          (hamiltonPField (I := I) (S.base.metric r) y)
          ((U y).product (W y)) +
        inner0S (I := I) (S.base.metric r) y 2
          (hamiltonMOriginField (I := I) origin r
            (S.base.metric r) y)
          ((W y).product (W y)) +
        a / (r - origin) *
          (h y * normSq0S (I := I) (S.base.metric r) y 1 (W y)) +
        psi * normSq0S (I := I) (S.base.metric r) y 2 (U y)) := by
  have hK : ContMDiff I 𝓘(Real, Real) ∞ (fun y : M =>
      inner0S (I := I) (S.base.metric r) y 4
        (Tensor0SField.domDomCongr ∞ curvatureSlotSwap
          (S.base.rm04 r) y)
        ((U y).product (U y))) := by
    simpa only [Nat.reduceAdd] using
      (inner0S_product_contMDiff (I := I) (S.base.metric r)
        (Tensor0SField.domDomCongr ∞ curvatureSlotSwap (S.base.rm04 r)) U U)
  have hP : ContMDiff I 𝓘(Real, Real) ∞ (fun y : M =>
      inner0S (I := I) (S.base.metric r) y 3
        (hamiltonPField (I := I) (S.base.metric r) y)
        ((U y).product (W y))) := by
    simpa only [Nat.reduceAdd] using
      (inner0S_product_contMDiff (I := I) (S.base.metric r)
        (hamiltonPField (I := I) (S.base.metric r)) U W)
  have hM : ContMDiff I 𝓘(Real, Real) ∞ (fun y : M =>
      inner0S (I := I) (S.base.metric r) y 2
        (hamiltonMOriginField (I := I) origin r (S.base.metric r) y)
        ((W y).product (W y))) := by
    simpa only [Nat.reduceAdd] using
      (inner0S_product_contMDiff (I := I) (S.base.metric r)
        (hamiltonMOriginField (I := I) origin r (S.base.metric r)) W W)
  have hW : ContMDiff I 𝓘(Real, Real) ∞ (fun y : M =>
      normSq0S (I := I) (S.base.metric r) y 1 (W y)) :=
    normSq0S_smooth (I := I) (S.base.metric r) W
  have hU : ContMDiff I 𝓘(Real, Real) ∞ (fun y : M =>
      normSq0S (I := I) (S.base.metric r) y 2 (U y)) :=
    normSq0S_smooth (I := I) (S.base.metric r) U
  exact (((hK.add (contMDiff_const.mul hP)).add hM).add
    (contMDiff_const.mul (hh.mul hW))).add (contMDiff_const.mul hU)

omit [CompleteSpace E] [SigmaCompactSpace M] in
private theorem tensor0S_family_eventually_ne_zero
    {s : Nat} (t : Real) (x : M)
    (A : Real →
      Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ s)
    (hAjoint : ContMDiff (I.prod 𝓘(Real, Real))
      (I.prod 𝓘(Real, Tensor0SModel s Real E)) ∞
      (fun p : M × Real ↦
        (⟨p.1, A p.2 p.1⟩ :
          Bundle.TotalSpace (Tensor0SModel s Real E)
            (fun y : M ↦ Tensor0SSpace s I y))))
    (hne : A t x ≠ 0) :
    ∀ᶠ p in nhds (t, x), A p.1 p.2 ≠ 0 := by
  have hswap : Continuous (fun p : Real × M ↦ (p.2, p.1)) :=
    continuous_snd.prodMk continuous_fst
  have htotal : Continuous (fun p : Real × M ↦
      (Bundle.TotalSpace.mk' (Tensor0SModel s Real E) p.2
        (A p.1 p.2) :
          Bundle.TotalSpace (Tensor0SModel s Real E)
            (fun y : M ↦ Tensor0SSpace s I y))) :=
    hAjoint.continuous.comp hswap
  have hzero : Continuous (fun p : Real × M ↦
      Bundle.zeroSection (Tensor0SModel s Real E)
        (fun y : M ↦ Tensor0SSpace s I y) p.2) :=
    (continuous_zeroSection Real
      (F := Tensor0SModel s Real E)
      (E := fun y : M ↦ Tensor0SSpace s I y)).comp continuous_snd
  have hpoint :
      (Bundle.TotalSpace.mk' (Tensor0SModel s Real E) x (A t x) :
          Bundle.TotalSpace (Tensor0SModel s Real E)
            (fun y : M ↦ Tensor0SSpace s I y)) ≠
        Bundle.zeroSection (Tensor0SModel s Real E)
          (fun y : M ↦ Tensor0SSpace s I y) x := by
    intro hzeroEq
    apply hne
    exact Bundle.TotalSpace.mk_inj.mp hzeroEq
  have hnear : ∀ᶠ p in nhds (t, x),
      (Bundle.TotalSpace.mk' (Tensor0SModel s Real E) p.2 (A p.1 p.2) :
          Bundle.TotalSpace (Tensor0SModel s Real E)
            (fun y : M ↦ Tensor0SSpace s I y)) ≠
        Bundle.zeroSection (Tensor0SModel s Real E)
          (fun y : M ↦ Tensor0SSpace s I y) p.2 :=
    (htotal.continuousAt.ne_iff_eventually_ne hzero.continuousAt).mp hpoint
  filter_upwards [hnear] with p hp
  intro hpzero
  apply hp
  rw [hpzero]
  rfl

omit [CompleteSpace E] [SigmaCompactSpace M] in
private theorem hamilton_test_carrier_eventually_ne_zero
    (t : Real) (x : M)
    (U : ∀ (_ : Real) (y : M),
      HamiltonHarnackTwoForm (TangentSpace I y))
    (U_tensor : Real →
      Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
    (W : Real →
      Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1)
    (hU_tensor : ∀ r y, (U r y).toTensor0S = U_tensor r y)
    (hUjoint : ContMDiff (I.prod 𝓘(Real, Real))
      (I.prod 𝓘(Real, Tensor0SModel 2 Real E)) ∞
      (fun p : M × Real ↦
        (⟨p.1, U_tensor p.2 p.1⟩ :
          Bundle.TotalSpace (Tensor0SModel 2 Real E)
            (fun y : M ↦ Tensor0SSpace 2 I y))))
    (hWjoint : ContMDiff (I.prod 𝓘(Real, Real))
      (I.prod 𝓘(Real, Tensor0SModel 1 Real E)) ∞
      (fun p : M × Real ↦
        (⟨p.1, W p.2 p.1⟩ :
          Bundle.TotalSpace (Tensor0SModel 1 Real E)
            (fun y : M ↦ Tensor0SSpace 1 I y))))
    (hne : (U t x, W t x) ≠ 0) :
    ∀ᶠ p in nhds (t, x), (U p.1 p.2, W p.1 p.2) ≠ 0 := by
  by_cases hUzero : U t x = 0
  · have hWne : W t x ≠ 0 := by
      intro hWzero
      apply hne
      exact Prod.ext hUzero hWzero
    have hnear := tensor0S_family_eventually_ne_zero
      (I := I) t x W hWjoint hWne
    filter_upwards [hnear] with p hp
    intro hzero
    exact hp (congrArg Prod.snd hzero)
  · have hUTensorNe : U_tensor t x ≠ 0 := by
      rw [← hU_tensor t x]
      exact harnackTwoForm_toTensor0S_ne_zero (I := I) hUzero
    have hnear := tensor0S_family_eventually_ne_zero
      (I := I) t x U_tensor hUjoint hUTensorNe
    filter_upwards [hnear] with p hp
    intro hzero
    apply hp
    have hUzeroAt : U p.1 p.2 = 0 := congrArg Prod.fst hzero
    rw [← hU_tensor p.1 p.2, hUzeroAt]
    exact map_zero _

theorem HamiltonHarnack.exists_hamiltonPerturbedHarnackQuadraticValue_strict_support
    [I.Boundaryless]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {origin stop reactionK S0 reactionB reactionC Ch barrierA barrierB
      kappa epsilon t : Real}
    (ht : t ∈ Set.Ioc origin stop)
    (hreg : Set.Ioc origin stop ⊆ D.regular)
    (hS0 : 0 ≤ S0) (helapsed : t - origin ≤ S0)
    (hderiv : ∀ k : Nat, k ≤ 2 → ∀ x : M,
      nablaKRm04NormSqIntrinsic (I := I) S k t x ≤ reactionK)
    (hReactionB : reactionB = Real.sqrt reactionK +
      (Module.finrank Real E : Real) * Real.sqrt reactionK +
      (Module.finrank Real E : Real) * Real.sqrt reactionK +
      S0 * ((Module.finrank Real E : Real) ^ 2 * Real.sqrt reactionK +
        (Module.finrank Real E : Real) ^ 3 * (Real.sqrt reactionK) ^ 2) +
      (Module.finrank Real E : Real) * Real.sqrt reactionK / 2)
    (hReactionCphi : 2 * (reactionB + 1) *
      (Module.finrank Real E : Real) ^ 3 ≤ reactionC)
    (hReactionCpsiW :
      2 * reactionB * S0 * (Module.finrank Real E : Real) ^ 3 +
        4 * reactionB * S0 ^ 2 * (Module.finrank Real E : Real) ^ 4 +
        reactionB * S0 ^ 2 * (Module.finrank Real E : Real) ^ 2 +
        4 * reactionB ^ 2 * S0 ^ 2 *
          (Module.finrank Real E : Real) ^ 2 +
        (Module.finrank Real E : Real) ^ 2 ≤ reactionC)
    (hReactionCpsiU :
      4 * reactionB * (Module.finrank Real E : Real) ^ 3 +
        (8 * reactionB + 4) * (Module.finrank Real E : Real) ^ 4 +
        reactionB * (Module.finrank Real E : Real) +
        2 * reactionB * (Module.finrank Real E : Real) ^ 2 + 1 ≤ reactionC)
    (hCA : reactionC < barrierA - Ch) (hCB : reactionC < barrierB)
    (hkappa : 0 < kappa) (hepsilon : 0 < epsilon)
    (hsmall : ∀ s, s ∈ Set.Icc (0 : Real) (stop - origin) →
      reactionC * kappa * Real.exp ((barrierB - barrierA) * s) < 1)
    (hpsi1 : hamiltonBarrierPsi kappa epsilon barrierB origin t ≤ 1)
    (h : M → Real) (hh : ∀ y, 1 ≤ h y)
    (x : M) {U : Set M} (hU : IsOpen U) (hxU : x ∈ U)
    (hbar : M → Real)
    (hbarSmooth : ContMDiffOn I 𝓘(Real, Real) ∞ hbar U)
    (hbarEq : hbar x = h x)
    (hbarUpper : ∀ᶠ y in nhds x, h y ≤ hbar y)
    (hbarLap : laplacian (I := I)
      (LeviCivita (I := I) (S.base.metric t)) (S.base.metric t) hbar x ≤
        Ch * h x)
    (hnonnegative : ∀ y z,
      0 ≤ hamiltonPerturbedHarnackQuadraticValue
        (E := E) (I := I) (M := M) S origin
        (hamiltonBarrierPhi epsilon barrierA origin h)
        (hamiltonBarrierPsi kappa epsilon barrierB origin) t y z)
    (z : HarnackCarrierFiber (E := E) (I := I) (M := M) x)
    (hnull : hamiltonPerturbedHarnackQuadraticValue
      (E := E) (I := I) (M := M) S origin
      (hamiltonBarrierPhi epsilon barrierA origin h)
      (hamiltonBarrierPsi kappa epsilon barrierB origin) t x z = 0) :
    ∃ (extension : Real → ∀ y,
        HarnackCarrierFiber (E := E) (I := I) (M := M) y)
      (f : Real → M → Real) (timeDeriv : Real),
      extension t x = z ∧
      f t x = hamiltonPerturbedHarnackQuadraticValue
        (E := E) (I := I) (M := M) S origin
        (hamiltonBarrierPhi epsilon barrierA origin h)
        (hamiltonBarrierPsi kappa epsilon barrierB origin)
          t x (extension t x) ∧
      (∀ᶠ p in nhdsWithin (t, x) (Set.Ioc origin stop ×ˢ Set.univ),
        hamiltonPerturbedHarnackQuadraticValue
          (E := E) (I := I) (M := M) S origin
          (hamiltonBarrierPhi epsilon barrierA origin h)
          (hamiltonBarrierPsi kappa epsilon barrierB origin)
            p.1 p.2 (extension p.1 p.2) ≤ f p.1 p.2) ∧
      HasDerivWithinAt (fun s : Real ↦ f s x) timeDeriv
        (Set.Ioc origin stop) t ∧
      MDifferentiableAt I 𝓘(Real, Real) (f t) x ∧
      (∀ᶠ y in nhds x, MDifferentiableAt I 𝓘(Real, Real) (f t) y) ∧
      MDiffAt (T% fun y : M ↦
        gradientFun (I := I) (S.base.metric t) (f t) y) x ∧
      0 < timeDeriv - laplacian (I := I)
        (LeviCivita (I := I) (S.base.metric t))
          (S.base.metric t) (f t) x := by
  classical
  let _ := ‹SigmaCompactSpace M›
  let clock : HarnackClock := ⟨origin, t, ht.1⟩
  obtain ⟨basis0, horth0⟩ :=
    exists_orthonormal_basis (I := I) (S.base.metric t) x
  have hdim : Module.finrank Real (TangentSpace I x) =
      Module.finrank Real E := rfl
  let basis : Module.Basis (Fin (Module.finrank Real E)) Real
      (TangentSpace I x) := basis0.reindex (finCongr hdim)
  have horth : ∀ i j,
      (S.base.metric t).inner x (basis i) (basis j) =
        if i = j then (1 : Real) else 0 := by
    intro i j
    simp only [basis, Module.Basis.reindex_apply]
    rw [horth0]
    simp
  obtain ⟨htilde, htildeSmooth, htildeEq⟩ :=
    hbarSmooth.exists_contMDiff_eventuallyEq hU hxU
  have htildeEqX : htilde x = hbar x := htildeEq.self_of_nhds
  have hUpper : ∀ᶠ y in nhds x, h y ≤ htilde y := by
    filter_upwards [hbarUpper, htildeEq] with y hy hyEq
    rwa [hyEq]
  let a : Real → Real := fun r ↦
    epsilon * Real.exp (barrierA * (r - origin))
  let psi : Real → Real := fun r ↦
    kappa * epsilon * Real.exp (barrierB * (r - origin))
  have ha : HasDerivAt a (barrierA * a t) t := by
    have hraw : HasDerivAt a
        (epsilon * (Real.exp (barrierA * (t - origin)) * barrierA)) t := by
      simpa only [a, id_eq, mul_one] using
        (((((hasDerivAt_id t).sub_const origin).const_mul barrierA).exp).const_mul
          epsilon)
    convert hraw using 1
    simp only [a]
    ring
  have hpsi : HasDerivAt psi (barrierB * psi t) t := by
    have hraw : HasDerivAt psi
        ((kappa * epsilon) *
          (Real.exp (barrierB * (t - origin)) * barrierB)) t := by
      simpa only [psi, id_eq, mul_one] using
        (((((hasDerivAt_id t).sub_const origin).const_mul barrierB).exp).const_mul
          (kappa * epsilon))
    convert hraw using 1
    simp only [psi]
    ring
  let W₀ : StrongDual Real (TangentSpace I x) :=
    tensor0SOneFormToStrongDual (I := I) z.2
  obtain ⟨testU, testUTensor, testW, htestUTensor, htestUJoint,
      htestWJoint, htestUValue, htestWValue, hexact⟩ :=
    hamilton_perturbed_harnack_block_exact_evolution
      (I := I) S hS clock (hreg ht) x basis horth z.1 W₀ a psi htilde
        (barrierA * a t) (barrierB * psi t) ha hpsi htildeSmooth
  let extension : Real → ∀ y,
      HarnackCarrierFiber (E := E) (I := I) (M := M) y :=
    fun r y ↦ (testU r y, testW r y)
  let f : Real → M → Real := fun r y ↦
    inner0S (I := I) (S.base.metric r) y 4
        (Tensor0SField.domDomCongr ∞ curvatureSlotSwap
          (S.base.rm04 r) y)
        ((testUTensor r y).product (testUTensor r y)) +
      2 * inner0S (I := I) (S.base.metric r) y 3
        (hamiltonPField (I := I) (S.base.metric r) y)
        ((testUTensor r y).product (testW r y)) +
      inner0S (I := I) (S.base.metric r) y 2
        (hamiltonMOriginField (I := I) origin r (S.base.metric r) y)
        ((testW r y).product (testW r y)) +
      a r / (r - origin) *
        (htilde y * normSq0S (I := I) (S.base.metric r) y 1 (testW r y)) +
      psi r * normSq0S (I := I) (S.base.metric r) y 2 (testUTensor r y)
  let timeDeriv : Real := deriv (fun r : Real ↦ f r x) t
  have htestWBase : testW t x = z.2 := by
    ext slots
    calc
      testW t x slots = testW t x (fun _ : Fin 1 ↦ slots 0) := by
        congr 1
        funext i
        fin_cases i
        rfl
      _ = W₀ (slots 0) := htestWValue (slots 0)
      _ = z.2 (fun _ : Fin 1 ↦ slots 0) :=
        tensor0SOneFormToStrongDual_apply (I := I) z.2 (slots 0)
      _ = z.2 slots := by
        congr 1
        funext i
        fin_cases i
        rfl
  have htestUTensorBase : testUTensor t x = z.1.toTensor0S := by
    rw [← htestUTensor t x, htestUValue]
  have hextension : extension t x = z := by
    apply Prod.ext
    · exact htestUValue
    · exact htestWBase
  have hz : z ≠ 0 := by
    intro hz
    rw [hz, hamiltonPerturbedHarnackQuadraticValue_zero] at hnull
    norm_num at hnull
  have hbaseNe : (testU t x, testW t x) ≠ 0 := by
    intro hzero
    apply hz
    rw [← hextension]
    exact hzero
  have hfSmooth : ContMDiff I 𝓘(Real, Real) ∞ (f t) := by
    exact hamilton_perturbed_test_scalar_contMDiff
      (I := I) S origin t (testUTensor t) (testW t) (a t) (psi t)
        htilde htildeSmooth
  have hextensionNear : ∀ᶠ p in nhds (t, x), extension p.1 p.2 ≠ 0 := by
    exact hamilton_test_carrier_eventually_ne_zero
      (I := I) t x testU testUTensor testW
        htestUTensor htestUJoint htestWJoint hbaseNe
  have hupperWithin : ∀ᶠ p in nhdsWithin (t, x)
      (Set.Ioc origin stop ×ˢ Set.univ),
      hamiltonPerturbedHarnackQuadraticValue
        (E := E) (I := I) (M := M) S origin
        (hamiltonBarrierPhi epsilon barrierA origin h)
        (hamiltonBarrierPsi kappa epsilon barrierB origin)
          p.1 p.2 (extension p.1 p.2) ≤ f p.1 p.2 := by
    have hspace : Filter.Tendsto (fun p : Real × M ↦ p.2)
        (nhdsWithin (t, x) (Set.Ioc origin stop ×ˢ Set.univ))
        (nhds x) := continuousAt_snd.mono_left inf_le_left
    filter_upwards [hextensionNear.filter_mono inf_le_left, hspace hUpper,
      self_mem_nhdsWithin] with p hpne hpUpper hpDomain
    have hpReg : p.1 ∈ D.regular := by
      exact hreg hpDomain.1
    have hpOrigin : origin < p.1 := hpDomain.1.1
    rw [hamiltonPerturbedHarnackQuadraticValue_of_ne_zero
      S origin (hamiltonBarrierPhi epsilon barrierA origin h)
        (hamiltonBarrierPsi kappa epsilon barrierB origin)
          p.1 hpOrigin p.2 (extension p.1 p.2) hpne]
    change hamiltonPerturbedHarnackQuadraticAt (I := I) S
        ⟨origin, p.1, hpOrigin⟩
          (hamiltonBarrierPhi epsilon barrierA origin h p.1 p.2)
          (hamiltonBarrierPsi kappa epsilon barrierB origin p.1)
          p.2 (testU p.1 p.2) (testW p.1 p.2) ≤ f p.1 p.2
    have hfQp : f p.1 p.2 =
        hamiltonPerturbedHarnackQuadraticAt (I := I) S
          ⟨origin, p.1, hpOrigin⟩
            (a p.1 * htilde p.2) (psi p.1) p.2
            (testU p.1 p.2) (testW p.1 p.2) := by
      rw [hamiltonPerturbedHarnackQuadraticAt_eq_inner
        (I := I) S hS ⟨origin, p.1, hpOrigin⟩ hpReg]
      simp only [f, htestUTensor, HarnackClock.elapsed,
        normSq0S_eq_inner, Tensor0SField.domDomCongr_apply]
      ring_nf
    rw [hfQp]
    have hfactorNonneg :
        0 ≤ epsilon * Real.exp (barrierA * (p.1 - origin)) := by
      positivity
    have hphiLe :
        epsilon * Real.exp (barrierA * (p.1 - origin)) * h p.2 ≤
          epsilon * Real.exp (barrierA * (p.1 - origin)) * htilde p.2 :=
      mul_le_mul_of_nonneg_left hpUpper hfactorNonneg
    have hshiftLe :
        (epsilon * Real.exp (barrierA * (p.1 - origin)) * h p.2 /
            (p.1 - origin)) *
              normSq0S (I := I) (S.base.metric p.1) p.2 1 (testW p.1 p.2) ≤
          (epsilon * Real.exp (barrierA * (p.1 - origin)) * htilde p.2 /
            (p.1 - origin)) *
              normSq0S (I := I) (S.base.metric p.1) p.2 1
                (testW p.1 p.2) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hphiLe (sub_nonneg.mpr hpOrigin.le))
        (normSq0S_nonneg (I := I) (S.base.metric p.1) p.2 1
          (testW p.1 p.2))
    unfold hamiltonPerturbedHarnackQuadraticAt
    dsimp only [hamiltonBarrierPhi, hamiltonBarrierPsi, a, psi,
      HarnackClock.elapsed]
    linarith only [hshiftLe]
  have htime : HasDerivWithinAt (fun r : Real ↦ f r x) timeDeriv
      (Set.Ioc origin stop) t := by
    have htimeAt : HasDerivAt (fun r : Real ↦ f r x) timeDeriv t := by
      exact hexact.1
    exact htimeAt.hasDerivWithinAt
  have hlapEq : laplacian (I := I)
      (LeviCivita (I := I) (S.base.metric t)) (S.base.metric t) htilde x =
        laplacian (I := I) (LeviCivita (I := I) (S.base.metric t))
          (S.base.metric t) hbar x :=
    laplacian_congr_of_eventuallyEq (I := I)
      (LeviCivita (I := I) (S.base.metric t)) (S.base.metric t)
      htildeSmooth.contMDiffAt
      ((hbarSmooth x hxU).contMDiffAt (hU.mem_nhds hxU)) htildeEq
  let phi0 : Real := a t * htilde x
  let Lphi0 : Real := barrierA * a t * htilde x - a t *
    laplacian (I := I) (LeviCivita (I := I) (S.base.metric t))
      (S.base.metric t) htilde x
  let psi0 : Real := psi t
  have hphi0 : 0 ≤ phi0 := by
    have hhtilde : 0 ≤ htilde x := by
      rw [htildeEqX, hbarEq]
      exact (zero_le_one.trans (hh x))
    exact mul_nonneg (by dsimp only [a]; positivity) hhtilde
  have hpsi0 : 0 ≤ psi0 := by
    dsimp only [psi0, psi]
    positivity
  have hpsi0one : psi0 ≤ 1 := by
    simpa only [psi0, psi, hamiltonBarrierPsi] using hpsi1
  have hphiPsi : reactionC * psi0 < phi0 := by
    have hraw := hamilton_barrier_phi_gt_control_mul_psi
      (M := M) (x := x) ht.1.le ht.2 hepsilon (hh x) hsmall
    simpa only [phi0, psi0, a, psi, htildeEqX, hbarEq,
      hamiltonBarrierPhi, hamiltonBarrierPsi] using hraw
  have hLphi : reactionC * phi0 < Lphi0 := by
    have hlap : laplacian (I := I)
        (LeviCivita (I := I) (S.base.metric t))
          (S.base.metric t) htilde x ≤ Ch * htilde x := by
      rw [hlapEq, htildeEqX, hbarEq]
      exact hbarLap
    have hraw := hamilton_barrier_supported_phi_heat_gt_control_mul_phi
      (origin := origin) (t := t) hCA hepsilon
        (by simpa only [htildeEqX, hbarEq] using hh x) hlap
    dsimp only [phi0, Lphi0, a]
    nlinarith only [hraw]
  have hpsiDeriv : reactionC * psi0 < barrierB * psi0 := by
    simpa only [psi0, psi, hamiltonBarrierPsi] using
      (hamilton_barrier_psi_derivative_gt_control_mul_psi
        hCB hkappa hepsilon :
          reactionC * hamiltonBarrierPsi kappa epsilon barrierB origin t <
            barrierB * hamiltonBarrierPsi kappa epsilon barrierB origin t)
  have hWcoefficient : 0 < Lphi0 / clock.elapsed +
      phi0 / clock.elapsed ^ 2 - reactionC * psi0 / clock.elapsed ^ 2 -
        reactionC * phi0 / clock.elapsed := by
    have hfirst : 0 < (Lphi0 - reactionC * phi0) / clock.elapsed :=
      div_pos (sub_pos.mpr hLphi) clock.elapsed_pos
    have hsecond : 0 < (phi0 - reactionC * psi0) / clock.elapsed ^ 2 :=
      div_pos (sub_pos.mpr hphiPsi) (sq_pos_of_pos clock.elapsed_pos)
    rw [show Lphi0 / clock.elapsed + phi0 / clock.elapsed ^ 2 -
        reactionC * psi0 / clock.elapsed ^ 2 -
          reactionC * phi0 / clock.elapsed =
        (Lphi0 - reactionC * phi0) / clock.elapsed +
          (phi0 - reactionC * psi0) / clock.elapsed ^ 2 by ring]
    exact add_pos hfirst hsecond
  have hQnonnegative : ∀
      (U₀ : HamiltonHarnackTwoForm (TangentSpace I x))
      (W : Tensor0SSpace 1 I x),
      0 ≤ hamiltonPerturbedHarnackQuadraticAt
        (I := I) S clock phi0 psi0 x U₀ W := by
    intro U₀ W
    by_cases hcarrier : (U₀, W) = 0
    · have hU₀ : U₀ = 0 := congrArg Prod.fst hcarrier
      have hW : W = 0 := congrArg Prod.snd hcarrier
      rw [hU₀, hW]
      have hscale := hamiltonPerturbedHarnackQuadraticAt_smul
        (I := I) S clock phi0 psi0 x 0 U₀ W
      have hzero : hamiltonPerturbedHarnackQuadraticAt
          (I := I) S clock phi0 psi0 x 0 0 = 0 := by
        simpa using hscale
      exact hzero.ge
    · have hvalue := hnonnegative x (U₀, W)
      rw [hamiltonPerturbedHarnackQuadraticValue_of_ne_zero
        S origin (hamiltonBarrierPhi epsilon barrierA origin h)
          (hamiltonBarrierPsi kappa epsilon barrierB origin)
            t ht.1 x (U₀, W) hcarrier] at hvalue
      simpa only [phi0, psi0, a, psi, htildeEqX, hbarEq,
        hamiltonBarrierPhi, hamiltonBarrierPsi] using hvalue
  have hQzero : hamiltonPerturbedHarnackQuadraticAt
      (I := I) S clock phi0 psi0 x z.1 z.2 = 0 := by
    have hvalueZero := hnull
    rw [hamiltonPerturbedHarnackQuadraticValue_of_ne_zero
      S origin (hamiltonBarrierPhi epsilon barrierA origin h)
        (hamiltonBarrierPsi kappa epsilon barrierB origin) t ht.1 x z hz] at hvalueZero
    simpa only [phi0, psi0, a, psi, htildeEqX, hbarEq,
      hamiltonBarrierPhi, hamiltonBarrierPsi] using hvalueZero
  have hRhs := hamilton_perturbed_harnack_exact_rhs_pos_of_null
    (I := I) S hS clock (hreg ht) x basis horth reactionK S0 reactionB reactionC
      phi0 Lphi0 psi0 (barrierB * psi0) hS0 (by
        simpa only [clock, HarnackClock.elapsed] using helapsed)
      (fun k hk ↦ hderiv k hk x) (by
        simpa only using hReactionB) (by simpa only using hReactionCphi)
      (by simpa only using hReactionCpsiW) (by simpa only using hReactionCpsiU)
      hphi0 hpsi0 hpsi0one hQnonnegative z.1 z.2 hQzero hz
      hWcoefficient (sub_pos.mpr hpsiDeriv)
  have hstrict : 0 < timeDeriv - laplacian (I := I)
      (LeviCivita (I := I) (S.base.metric t))
        (S.base.metric t) (f t) x := by
    have hevolution := hexact.2
    have hWcomp (i : Fin (Module.finrank Real E)) :
        z.2 (fun _ : Fin 1 ↦ basis i) = z.2 ![basis i] := by
      congr 1
      funext j
      fin_cases j
      rfl
    have hevolution' : timeDeriv - laplacian (I := I)
        (LeviCivita (I := I) (S.base.metric t))
          (S.base.metric t) (f t) x =
        perturbedBlockReaction S clock basis
          (fun i j => z.1 ![basis i, basis j]) (fun i => z.2 ![basis i])
          phi0 psi0 Lphi0 (barrierB * psi0) := by
      simpa only [f, timeDeriv, clock, phi0, Lphi0, psi0,
        W₀, tensor0SOneFormToStrongDual_apply, hWcomp, hamiltonBarrierPhi,
        hamiltonBarrierPsi, laplacianAt, flowG, SolutionFamily.connection,
        LeviCivita] using! hevolution
    rw [hevolution']
    exact hRhs
  have hvalue : f t x = hamiltonPerturbedHarnackQuadraticValue
      (E := E) (I := I) (M := M) S origin
      (hamiltonBarrierPhi epsilon barrierA origin h)
      (hamiltonBarrierPsi kappa epsilon barrierB origin)
        t x (extension t x) := by
    rw [hextension]
    rw [hamiltonPerturbedHarnackQuadraticValue_of_ne_zero
      S origin (hamiltonBarrierPhi epsilon barrierA origin h)
        (hamiltonBarrierPsi kappa epsilon barrierB origin) t ht.1 x z hz]
    have hfQt : f t x = hamiltonPerturbedHarnackQuadraticAt
        (I := I) S clock phi0 psi0 x z.1 z.2 := by
      rw [hamiltonPerturbedHarnackQuadraticAt_eq_inner
        (I := I) S hS clock (hreg ht)]
      simp only [f, clock, phi0, psi0, a, psi, htestUTensorBase,
        htestWBase, htildeEqX, hbarEq,
        HarnackClock.elapsed, normSq0S_eq_inner,
        Tensor0SField.domDomCongr_apply]
      ring_nf
    simpa only [clock, phi0, psi0, a, psi, htildeEqX, hbarEq,
      hamiltonBarrierPhi, hamiltonBarrierPsi] using hfQt
  refine ⟨extension, f, timeDeriv, hextension, hvalue, hupperWithin, htime,
    hfSmooth.mdifferentiableAt (by simp),
    Filter.Eventually.of_forall (fun y ↦ hfSmooth.mdifferentiableAt (by simp)),
    gradientFun_mdiffAt (I := I) (S.base.metric t) hfSmooth x, hstrict⟩

end DifferentialGeometry.PDE.RicciFlow
