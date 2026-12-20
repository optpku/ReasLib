/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Matrix.BlockEvolution

/-! # Evolution of the perturbed matrix quadratic form -/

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
private theorem scalar_time_space_product_evolution_within
    {G : MetricConnectionFamily (I := I) (M := M) ℝ}
    {t : ℝ} {x : M} {T : Set ℝ}
    (c : ℝ → ℝ) (φ : ℝ → M → ℝ) (F : ℝ → M → ℝ)
    (c' dφ dF LF : ℝ)
    (hc : HasDerivWithinAt c c' T t)
    (hφtime : HasDerivWithinAt (fun r : ℝ => φ r x) dφ T t)
    (hφ : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (φ t) x)
    (hFtime : HasDerivWithinAt (fun r : ℝ => F r x) dF T t)
    (hF : ContMDiffAt I 𝓘(ℝ, ℝ) 2 (F t) x)
    (hcross : (G.metric t).inner x (gradientAt (I := I) G t (φ t) x)
      (gradientAt (I := I) G t (F t) x) = 0)
    (hFheat : dF - laplacianAt (I := I) G t (F t) x = LF) :
    let q := fun r y => c r * (φ r y * F r y)
    let d := c' * (φ t x * F t x) + c t * (dφ * F t x + φ t x * dF)
    HasDerivWithinAt (fun r : ℝ => q r x) d T t ∧
      d - laplacianAt (I := I) G t (q t) x =
        (c' * φ t x - c t * laplacianAt (I := I) G t (φ t) x + c t * dφ) * F t x +
          c t * φ t x * LF := by
  dsimp only
  let q := fun r y => c r * (φ r y * F r y)
  let d := c' * (φ t x * F t x) + c t * (dφ * F t x + φ t x * dF)
  have htime : HasDerivWithinAt (fun r : ℝ => q r x) d T t := by
    have hprod : HasDerivWithinAt (fun r : ℝ => φ r x * F r x)
        (dφ * F t x + φ t x * dF) T t := hφtime.mul hFtime
    have hmul : HasDerivWithinAt (fun r : ℝ => c r * (φ r x * F r x))
        (c' * (φ t x * F t x) + c t * (dφ * F t x + φ t x * dF)) T t :=
      hc.mul hprod
    simpa only [q, d] using hmul
  refine ⟨htime, ?_⟩
  have hφnear : ∀ᶠ y in nhds x, ContMDiffAt I 𝓘(ℝ, ℝ) 2 (φ t) y :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by decide)).mp hφ
  have hFnear : ∀ᶠ y in nhds x, ContMDiffAt I 𝓘(ℝ, ℝ) 2 (F t) y :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by decide)).mp hF
  have hφmdiff : ∀ᶠ y in nhds x, MDifferentiableAt I 𝓘(ℝ, ℝ) (φ t) y :=
    hφnear.mono fun y hy => hy.mdifferentiableAt (by decide)
  have hFmdiff : ∀ᶠ y in nhds x, MDifferentiableAt I 𝓘(ℝ, ℝ) (F t) y :=
    hFnear.mono fun y hy => hy.mdifferentiableAt (by decide)
  have hprodmdiff : ∀ᶠ y in nhds x,
      MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z : M => φ t z * F t z) y :=
    (hφmdiff.and hFmdiff).mono fun y hy => hy.1.mul hy.2
  have hgradφ : MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric t) (φ t) y) x :=
    (gradientFun_contMDiffAt_one (I := I) (G.metric t) hφ).mdifferentiableAt (by simp)
  have hgradF : MDiffAt (T% fun y : M => gradientFun (I := I) (G.metric t) (F t) y) x :=
    (gradientFun_contMDiffAt_one (I := I) (G.metric t) hF).mdifferentiableAt (by simp)
  have hgradprod : MDiffAt
      (T% fun y : M => gradientFun (I := I) (G.metric t) (fun z : M => φ t z * F t z) y) x :=
    mdifferentiableAt_gradientFun_mul (I := I) (G.metric t) hφmdiff hFmdiff hgradφ hgradF
  have hlapScale : laplacianAt (I := I) G t (q t) x =
      c t * laplacianAt (I := I) G t (fun z : M => φ t z * F t z) x := by
    have h := laplacianAt_smul_at (I := I) G t (c t) hprodmdiff hgradprod
    change laplacianAt (I := I) G t (fun y : M => c t * (φ t y * F t y)) x =
      c t * laplacianAt (I := I) G t (fun z : M => φ t z * F t z) x at h
    simpa only [q] using h
  have hlapMul : laplacianAt (I := I) G t (fun z : M => φ t z * F t z) x =
      φ t x * laplacianAt (I := I) G t (F t) x +
        F t x * laplacianAt (I := I) G t (φ t) x +
          2 * (G.metric t).inner x
            (gradientAt (I := I) G t (φ t) x) (gradientAt (I := I) G t (F t) x) := by
    have h := laplacian_mul_at (I := I) (G.connection t) (G.metric t) hφmdiff hFmdiff hgradφ hgradF
    simpa only [laplacianAt, gradientAt] using h
  have hlap : laplacianAt (I := I) G t (q t) x =
      c t * (φ t x * laplacianAt (I := I) G t (F t) x +
        F t x * laplacianAt (I := I) G t (φ t) x) := by
    rw [hlapScale, hlapMul, hcross]
    ring
  rw [hlap]
  linear_combination (c t * φ t x) * hFheat

omit [SigmaCompactSpace M] in
theorem hamilton_perturbed_harnack_block_exact_evolution_of_phi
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
        clock.time)
    {T : Set Real} (hT : UniqueDiffWithinAt Real T clock.time)
    (phi : Real → M → Real) (psi : Real → Real) (phi' psi' : Real)
    (hphi : HasDerivWithinAt (fun r : Real => phi r x) phi' T clock.time)
    (hpsi : HasDerivWithinAt psi psi' T clock.time)
    (hh : ContMDiffAt I 𝓘(Real, Real) 2 (phi clock.time) x) :
    let q := perturbedTestQuadratic S clock U_tensor W phi psi
    HasDerivWithinAt (fun r : Real => q r x)
        (derivWithin (fun r : Real => q r x) T clock.time) T clock.time ∧
      derivWithin (fun r : Real => q r x) T clock.time -
          laplacianAt (I := I) (flowG (I := I) S) clock.time
            (q clock.time) x =
        perturbedBlockReaction S clock basis
          (fun i j => U_tensor clock.time x (vec2 (basis i) (basis j)))
          (fun i => W clock.time x (fun _ : Fin 1 => basis i))
          (phi clock.time x) (psi clock.time)
          (phi' - laplacianAt (flowG S) clock.time (phi clock.time) x) psi' := by
  classical
  dsimp only
  let qBase := testQuadratic S clock U_tensor W
  let FW := fun r y =>
    normSq0S (I := I) (S.base.metric r) y 1 (W r y)
  let FU := fun r y =>
    normSq0S (I := I) (S.base.metric r) y 2 (U_tensor r y)
  let c : Real → Real := fun r => (r - clock.origin)⁻¹
  let qW := fun r y => c r * (phi r y * FW r y)
  let qU := fun r y => psi r * FU r y
  let q := fun r y => qBase r y + qW r y + qU r y
  obtain ⟨hBaseTime, hBaseHeat⟩ :=
    hamilton_harnack_block_exact_evolution_of_tensor_test_jet
      (I := I) S hS clock ht x basis horth U_tensor W hUskew hDW hDU
        hUtime hWtime
  obtain ⟨dW, hFWTime, hFWHeat⟩ :=
    hamiltonTestW_normSq_evolution
      (I := I) S hS clock ht x basis horth W hWtime hDW
  obtain ⟨dU, hFUTime, hFUHeat⟩ :=
    hamiltonTestU_normSq_evolution
      (I := I) S hS clock ht x basis horth U_tensor hUtime
  have hc : HasDerivWithinAt c (-(1 / clock.elapsed ^ 2)) T clock.time := by
    have hsub : HasDerivWithinAt (fun r : Real => r - clock.origin)
        (1 : Real) T clock.time :=
      (hasDerivWithinAt_id clock.time T).sub_const clock.origin
    have hinv := hsub.inv (sub_ne_zero.mpr (ne_of_gt clock.origin_lt_time))
    refine hinv.congr_deriv ?_
    simp only [HarnackClock.elapsed]
    ring
  have hFWSmooth : ContMDiff I 𝓘(Real, Real) ∞ (FW clock.time) := by
    simpa only [FW, flowG] using
      normSq0S_smooth (I := I) (S.base.metric clock.time) (W clock.time)
  have hFUSmooth : ContMDiff I 𝓘(Real, Real) ∞ (FU clock.time) := by
    simpa only [FU, flowG] using
      normSq0S_smooth (I := I) (S.base.metric clock.time) (U_tensor clock.time)
  have hFWSmoothAt : ContMDiffAt I 𝓘(Real, Real) 2 (FW clock.time) x :=
    hFWSmooth.contMDiffAt.of_le
      (WithTop.coe_le_coe.mpr le_top : (2 : ℕ∞ω) ≤ ∞)
  have hFUSmoothAt : ContMDiffAt I 𝓘(Real, Real) 2 (FU clock.time) x :=
    hFUSmooth.contMDiffAt.of_le
      (WithTop.coe_le_coe.mpr le_top : (2 : ℕ∞ω) ≤ ∞)
  have hFWgradZero : gradientFun (I := I) (S.base.metric clock.time)
      (FW clock.time) x = 0 := by
    simpa only [FW] using
      hamiltonTestW_normSq_gradient_eq_zero (I := I) S clock x W hDW
  have hWCross : (S.base.metric clock.time).inner x
      (gradientFun (I := I) (S.base.metric clock.time) (phi clock.time) x)
      (gradientFun (I := I) (S.base.metric clock.time) (FW clock.time) x) = 0 := by
    rw [hFWgradZero]
    simp
  obtain ⟨hQWTime, hQWHeatRaw⟩ :=
    scalar_time_space_product_evolution_within
      (I := I) (G := flowG (I := I) S) (t := clock.time) (x := x) (T := T)
      c phi FW (-(1 / clock.elapsed ^ 2)) phi' dW
      ((2 / clock.elapsed) * FW clock.time x)
      hc hphi hh hFWTime.hasDerivWithinAt hFWSmoothAt hWCross hFWHeat
  have hqW : qW clock.time =
      (fun r y => c r * (phi r y * FW r y)) clock.time := rfl
  have hQWHeat :
      (-(1 / clock.elapsed ^ 2) * (phi clock.time x * FW clock.time x) +
        c clock.time * (phi' * FW clock.time x + phi clock.time x * dW)) -
          laplacianAt (I := I) (flowG (I := I) S) clock.time
            (qW clock.time) x =
        ((phi' - laplacianAt (I := I) (flowG (I := I) S) clock.time
              (phi clock.time) x) / clock.elapsed +
            phi clock.time x / clock.elapsed ^ 2) * FW clock.time x := by
    rw [hqW, hQWHeatRaw]
    have hcValue : c clock.time = 1 / clock.elapsed := by
      simp only [c, HarnackClock.elapsed, one_div]
    rw [hcValue]
    field_simp [clock.elapsed_ne_zero]
    ring
  have hOneSmooth : ContMDiff I 𝓘(Real, Real) ∞ (fun _ : M => (1 : Real)) :=
    contMDiff_const
  have hOneSmoothAt : ContMDiffAt I 𝓘(Real, Real) 2 (fun _ : M => (1 : Real)) x :=
    hOneSmooth.contMDiffAt.of_le
      (WithTop.coe_le_coe.mpr le_top : (2 : ℕ∞ω) ≤ ∞)
  have hUCross : (S.base.metric clock.time).inner x
      (gradientFun (I := I) (S.base.metric clock.time)
        (fun _ : M => (1 : Real)) x)
      (gradientFun (I := I) (S.base.metric clock.time) (FU clock.time) x) = 0 := by
    rw [gradientFun_const]
    simp
  obtain ⟨hQUTimeRaw, _⟩ :=
    scalar_time_space_product_evolution_within
      (I := I) (G := flowG (I := I) S) (t := clock.time) (x := x) (T := T)
      psi (fun _ : Real => fun _ : M => (1 : Real)) FU psi' 0 dU
      (-2 * ∑ e : Fin n,
        inner0S (I := I) (S.base.metric clock.time) x 2
          (tensor0SCurry (I := I) (M := M) 2 x
            (metricNabla0S (S.base.metric clock.time) (U_tensor clock.time) x)
            (basis e))
          (tensor0SCurry (I := I) (M := M) 2 x
            (metricNabla0S (S.base.metric clock.time) (U_tensor clock.time) x)
            (basis e)))
      hpsi (hasDerivWithinAt_const clock.time T (1 : Real)) hOneSmoothAt
      hFUTime.hasDerivWithinAt hFUSmoothAt hUCross hFUHeat
  have hQUTerm : (fun r : Real => psi r * ((1 : Real) * FU r x)) =
      fun r : Real => qU r x := by
    funext r
    simp only [qU, one_mul]
  have hQUTime : HasDerivWithinAt (fun r : Real => qU r x)
      (psi' * FU clock.time x + psi clock.time * dU) T clock.time := by
    rw [← hQUTerm]
    simpa only [one_mul, zero_mul, zero_add, add_zero] using hQUTimeRaw
  have hLapURaw := laplacianAt_smul (I := I) (flowG (I := I) S)
    clock.time (psi clock.time)
    (hFUSmooth.mdifferentiable (by simp))
    (gradientFun_mdiffAt (I := I) (S.base.metric clock.time) hFUSmooth x)
  have hLapU : laplacianAt (I := I) (flowG (I := I) S) clock.time
      (qU clock.time) x =
        psi clock.time * laplacianAt (I := I) (flowG (I := I) S)
          clock.time (FU clock.time) x := by
    change laplacianAt (I := I) (flowG (I := I) S) clock.time
      ((psi clock.time) • FU clock.time) x = _
    exact hLapURaw
  have hQUHeat :
      (psi' * FU clock.time x + psi clock.time * dU) -
          laplacianAt (I := I) (flowG (I := I) S) clock.time
            (qU clock.time) x =
        psi' * FU clock.time x -
          2 * psi clock.time * ∑ e : Fin n,
            inner0S (I := I) (S.base.metric clock.time) x 2
              (tensor0SCurry (I := I) (M := M) 2 x
                (metricNabla0S (S.base.metric clock.time) (U_tensor clock.time) x)
                (basis e))
              (tensor0SCurry (I := I) (M := M) 2 x
                (metricNabla0S (S.base.metric clock.time) (U_tensor clock.time) x)
                (basis e)) := by
    have hFUHeat' : dU -
        laplacianAt (I := I) (flowG (I := I) S) clock.time
          (FU clock.time) x =
        -2 * ∑ e : Fin n,
          inner0S (I := I) (S.base.metric clock.time) x 2
            (tensor0SCurry (I := I) (M := M) 2 x
              (metricNabla0S (S.base.metric clock.time) (U_tensor clock.time) x)
              (basis e))
            (tensor0SCurry (I := I) (M := M) 2 x
              (metricNabla0S (S.base.metric clock.time) (U_tensor clock.time) x)
              (basis e)) := by
      simpa only [FU, flowG] using hFUHeat
    rw [hLapU]
    linear_combination psi clock.time * hFUHeat'
  have hBaseSmooth : ContMDiff I 𝓘(Real, Real) ∞ (qBase clock.time) := by
    have hK : ContMDiff I 𝓘(Real, Real) ∞
        (hamiltonKTestScalar (I := I) S U_tensor clock.time) := by
      change ContMDiff I 𝓘(Real, Real) ∞ (fun y : M =>
        inner0S (I := I) (S.base.metric clock.time) y 4
          (hamiltonKField (I := I) S clock.time y)
          ((U_tensor clock.time y).product (U_tensor clock.time y)))
      simpa only [Nat.reduceAdd] using
        (inner0S_product_contMDiff (I := I) (S.base.metric clock.time)
          (hamiltonKField (I := I) S clock.time)
          (U_tensor clock.time) (U_tensor clock.time))
    have hP : ContMDiff I 𝓘(Real, Real) ∞
        (hamiltonPTestScalar (I := I) S U_tensor W clock.time) := by
      change ContMDiff I 𝓘(Real, Real) ∞ (fun y : M =>
        inner0S (I := I) (S.base.metric clock.time) y 3
          (hamiltonPField (I := I) (S.base.metric clock.time) y)
          ((U_tensor clock.time y).product (W clock.time y)))
      simpa only [Nat.reduceAdd] using
        (inner0S_product_contMDiff (I := I) (S.base.metric clock.time)
          (hamiltonPField (I := I) (S.base.metric clock.time))
          (U_tensor clock.time) (W clock.time))
    have hM : ContMDiff I 𝓘(Real, Real) ∞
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
    change ContMDiff I 𝓘(Real, Real) ∞ (fun y : M =>
      hamiltonKTestScalar (I := I) S U_tensor clock.time y +
        2 * hamiltonPTestScalar (I := I) S U_tensor W clock.time y +
        hamiltonMTestScalar (I := I) S clock W clock.time y)
    exact (hK.add (contMDiff_const.mul hP)).add hM
  have hQUSmooth : ContMDiff I 𝓘(Real, Real) ∞ (qU clock.time) := by
    exact contMDiff_const.mul hFUSmooth
  have hQWprodSmooth : ContMDiffAt I 𝓘(Real, Real) 2
      (fun y : M => phi clock.time y * FW clock.time y) x :=
    (hh.mul hFWSmoothAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => by simp only [Pi.mul_apply])
  have hQWSmooth : ContMDiffAt I 𝓘(Real, Real) 2 (qW clock.time) x := by
    refine ((contMDiffAt_const : ContMDiffAt I 𝓘(Real, Real) 2
      (fun _ : M => c clock.time) x).mul hQWprodSmooth).congr_of_eventuallyEq ?_
    filter_upwards with y
    simp only [qW, Pi.mul_apply]
  have hQWmdiff : ∀ᶠ y in nhds x,
      MDifferentiableAt I 𝓘(Real, Real) (qW clock.time) y :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by decide)).mp hQWSmooth
      |>.mono fun y hy => hy.mdifferentiableAt (by decide)
  have hphi_md : ∀ᶠ y in nhds x,
      MDifferentiableAt I 𝓘(Real, Real) (phi clock.time) y :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by decide)).mp hh
      |>.mono fun y hy => hy.mdifferentiableAt (by decide)
  have hFW_md : ∀ᶠ y in nhds x,
      MDifferentiableAt I 𝓘(Real, Real) (FW clock.time) y :=
    (contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by decide)).mp hFWSmoothAt
      |>.mono fun y hy => hy.mdifferentiableAt (by decide)
  have hphi_grad : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (S.base.metric clock.time) (phi clock.time) y) x :=
    (gradientFun_contMDiffAt_one (I := I) (S.base.metric clock.time) hh)
      |>.mdifferentiableAt (by simp)
  have hFW_grad : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (S.base.metric clock.time) (FW clock.time) y) x :=
    gradientFun_mdiffAt (I := I) (S.base.metric clock.time) hFWSmooth x
  have hQWprodm : ∀ᶠ y in nhds x, MDifferentiableAt I 𝓘(Real, Real)
      (fun z : M => phi clock.time z * FW clock.time z) y := by
    filter_upwards [hphi_md, hFW_md] with y h1 h2
    exact (h1.mul h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => by simp only [Pi.mul_apply])
  have hQWprodgrad : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (S.base.metric clock.time)
        (fun z : M => phi clock.time z * FW clock.time z) y) x :=
    mdifferentiableAt_gradientFun_mul (I := I) (S.base.metric clock.time)
      hphi_md hFW_md hphi_grad hFW_grad
  have hQWgrad : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (S.base.metric clock.time) (qW clock.time) y) x :=
    mdifferentiableAt_gradientFun_const_mul (I := I) (S.base.metric clock.time)
      (c clock.time) hQWprodm hQWprodgrad
  have hBaseM : ∀ᶠ y in nhds x,
      MDifferentiableAt I 𝓘(Real, Real) (qBase clock.time) y :=
    Filter.Eventually.of_forall fun y => hBaseSmooth.mdifferentiable (by simp) y
  have hUM : ∀ᶠ y in nhds x,
      MDifferentiableAt I 𝓘(Real, Real) (qU clock.time) y :=
    Filter.Eventually.of_forall fun y => hQUSmooth.mdifferentiable (by simp) y
  have hBaseGrad : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (S.base.metric clock.time) (qBase clock.time) y) x :=
    gradientFun_mdiffAt (I := I) (S.base.metric clock.time) hBaseSmooth x
  have hUGrad : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (S.base.metric clock.time) (qU clock.time) y) x :=
    gradientFun_mdiffAt (I := I) (S.base.metric clock.time) hQUSmooth x
  have hBaseQWm : ∀ᶠ y in nhds x, MDifferentiableAt I 𝓘(Real, Real)
      (fun y : M => qBase clock.time y + qW clock.time y) y := by
    filter_upwards [hBaseM, hQWmdiff] with y h1 h2
    exact (h1.add h2).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => by simp only [Pi.add_apply])
  have hBaseQWgrad : MDiffAt (T% fun y : M =>
      gradientFun (I := I) (S.base.metric clock.time)
        (fun y : M => qBase clock.time y + qW clock.time y) y) x :=
    mdifferentiableAt_gradientFun_add (I := I) (S.base.metric clock.time)
      hBaseM hQWmdiff hBaseGrad hQWgrad
  have hLapBaseQW :
      laplacianAt (I := I) (flowG (I := I) S) clock.time
          (fun y : M => qBase clock.time y + qW clock.time y) x =
        laplacianAt (I := I) (flowG (I := I) S) clock.time
            (qBase clock.time) x +
          laplacianAt (I := I) (flowG (I := I) S) clock.time
            (qW clock.time) x := by
    simpa only [laplacianAt] using
      laplacian_add_at (I := I) ((flowG (I := I) S).connection clock.time)
        ((flowG (I := I) S).metric clock.time) hBaseM hQWmdiff hBaseGrad hQWgrad
  have hLapQ :
      laplacianAt (I := I) (flowG (I := I) S) clock.time
          (fun y : M => (qBase clock.time y + qW clock.time y) +
            qU clock.time y) x =
        laplacianAt (I := I) (flowG (I := I) S) clock.time
            (fun y : M => qBase clock.time y + qW clock.time y) x +
          laplacianAt (I := I) (flowG (I := I) S) clock.time
            (qU clock.time) x := by
    simpa only [laplacianAt] using
      laplacian_add_at (I := I) ((flowG (I := I) S).connection clock.time)
        ((flowG (I := I) S).metric clock.time) hBaseQWm hUM hBaseQWgrad hUGrad
  have hqsplit : q clock.time = fun y : M =>
      (qBase clock.time y + qW clock.time y) + qU clock.time y := rfl
  have hLap : laplacianAt (I := I) (flowG (I := I) S) clock.time
      (q clock.time) x =
        laplacianAt (I := I) (flowG (I := I) S) clock.time
            (qBase clock.time) x +
          laplacianAt (I := I) (flowG (I := I) S) clock.time
            (qW clock.time) x +
          laplacianAt (I := I) (flowG (I := I) S) clock.time
            (qU clock.time) x := by
    rw [hqsplit, hLapQ, hLapBaseQW]
  have hTimeRaw := (hBaseTime.hasDerivWithinAt.add hQWTime).add hQUTime
  change HasDerivWithinAt (fun r : Real => q r x) _ T clock.time at hTimeRaw
  have hTime : HasDerivWithinAt (fun r : Real => q r x)
      (derivWithin (fun r : Real => q r x) T clock.time) T clock.time := by
    exact hTimeRaw.congr_deriv (hTimeRaw.derivWithin hT).symm
  have hCombined : derivWithin (fun r : Real => q r x) T clock.time -
      laplacianAt (I := I) (flowG (I := I) S) clock.time
        (q clock.time) x =
      blockReaction S clock basis
        (fun i j => U_tensor clock.time x (vec2 (basis i) (basis j)))
        (fun i => W clock.time x (fun _ : Fin 1 => basis i)) +
        ((phi' - laplacianAt (I := I) (flowG (I := I) S) clock.time
              (phi clock.time) x) / clock.elapsed +
            phi clock.time x / clock.elapsed ^ 2) *
          FW clock.time x +
        psi' * FU clock.time x -
        2 * psi clock.time * ∑ e : Fin n,
          inner0S (I := I) (S.base.metric clock.time) x 2
            (tensor0SCurry (I := I) (M := M) 2 x
              (metricNabla0S (S.base.metric clock.time) (U_tensor clock.time) x)
              (basis e))
            (tensor0SCurry (I := I) (M := M) 2 x
              (metricNabla0S (S.base.metric clock.time) (U_tensor clock.time) x)
              (basis e)) := by
    rw [hTimeRaw.derivWithin hT, hLap]
    linear_combination hBaseHeat + hQWHeat + hQUHeat
  let Ric : Fin n → Fin n → Real := fun p q =>
    metricRicci (I := I) (M := M) (S.base.metric clock.time) x
      (vec2 (I := I) (basis p) (basis q))
  let Wc : Fin n → Real := fun p =>
    W clock.time x (fun _ : Fin 1 => basis p)
  have hDUcomp (e i j : Fin n) :
      metricNabla0S (S.base.metric clock.time) (U_tensor clock.time) x
          (vec3 (I := I) (basis e) (basis i) (basis j)) =
        hamiltonTestJetDU clock Ric
          (fun p q => if p = q then (1 : Real) else 0) Wc e i j := by
    change totalNabla0SFun (I := I) (M := M) 2
        (metricCov (I := I) (M := M) (S.base.metric clock.time))
        (U_tensor clock.time) x
          (vec3 (I := I) (basis e) (basis i) (basis j)) = _
    have hslots : vec3 (I := I) (basis e) (basis i) (basis j) =
        ![basis e, basis i, basis j] := by
      funext p
      fin_cases p <;> rfl
    rw [hslots, hDU]
    simp only [hamiltonTestJetDU, Ric, Wc, horth]
    have hslotsEI : vec2 (I := I) (basis e) (basis i) =
        ![basis e, basis i] := by
      funext p
      fin_cases p <;> rfl
    have hslotsEJ : vec2 (I := I) (basis e) (basis j) =
        ![basis e, basis j] := by
      funext p
      fin_cases p <;> rfl
    rw [← hslotsEI, ← hslotsEJ]
  have hinv := metricInverseInBasis_of_orthonormal (I := I) (S.base.metric clock.time) basis horth
  have hWCoord : FW clock.time x = ∑ i : Fin n, (Wc i) ^ 2 := by
    simpa only [FW, Wc, Matrix.vec_single_eq_const] using
      normSq0S_one_identity_eq_sum (I := I) (S.base.metric clock.time) x basis hinv (W clock.time x)
  have hUCoord : FU clock.time x = ∑ i : Fin n, ∑ j : Fin n,
      (U_tensor clock.time x
        (vec2 (I := I) (basis i) (basis j))) ^ 2 := by
    rw [show FU clock.time x = normSq0S (I := I) (S.base.metric clock.time) x 2 (U_tensor clock.time x) from rfl,
      normSq0S_two_identity_eq_sum (I := I) (S.base.metric clock.time) x basis hinv]
    simp_rw [Matrix.vec_pair_eq_ite]
    rfl
  have hDUCoord :
      (∑ e : Fin n,
        inner0S (I := I) (S.base.metric clock.time) x 2
          (tensor0SCurry (I := I) (M := M) 2 x
            (metricNabla0S (S.base.metric clock.time) (U_tensor clock.time) x)
            (basis e))
          (tensor0SCurry (I := I) (M := M) 2 x
            (metricNabla0S (S.base.metric clock.time) (U_tensor clock.time) x)
            (basis e))) =
        ∑ e : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          (hamiltonTestJetDU clock Ric
            (fun p q => if p = q then (1 : Real) else 0) Wc e i j) ^ 2 := by
    exact sum_inner0S_curry_three_eq_sum_sq_orthonormal
      (I := I) (S.base.metric clock.time) basis horth
      (metricNabla0S (S.base.metric clock.time) (U_tensor clock.time) x)
      (hamiltonTestJetDU clock Ric
        (fun p q => if p = q then (1 : Real) else 0) Wc) hDUcomp
  have hq : perturbedTestQuadratic S clock U_tensor W phi psi = q := by
    funext r y
    simp only [perturbedTestQuadratic, q, qBase, qW, qU, FW, FU, c, div_eq_mul_inv]
    ring
  rw [hq]
  refine ⟨hTime, ?_⟩
  rw [hCombined, hWCoord, hUCoord, hDUCoord]
  rfl

omit [SigmaCompactSpace M] in
theorem HamiltonHarnack.hamilton_perturbed_harnack_block_exact_evolution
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
    (W₀ : StrongDual Real (TangentSpace I x))
    (a psi : Real → Real) (h : M → Real) (a' psi' : Real)
    (ha : HasDerivAt a a' clock.time)
    (hpsi : HasDerivAt psi psi' clock.time)
    (hh : ContMDiff I 𝓘(Real, Real) ∞ h) :
    ∃ (U : ∀ (_ : Real) (y : M),
        HamiltonHarnackTwoForm (TangentSpace I y))
      (U_tensor : Real →
        Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 2)
      (W : Real →
        Tensor0SField (E := E) (H := H) (I := I) (M := M) ∞ 1),
      (∀ r y, (U r y).toTensor0S = U_tensor r y) ∧
      ContMDiff (I.prod 𝓘(Real, Real))
        (I.prod 𝓘(Real, Tensor0SModel 2 Real E)) ∞
        (fun p : M × Real =>
          (⟨p.1, U_tensor p.2 p.1⟩ :
            Bundle.TotalSpace (Tensor0SModel 2 Real E)
              (fun y : M => Tensor0SSpace 2 I y))) ∧
      ContMDiff (I.prod 𝓘(Real, Real))
        (I.prod 𝓘(Real, Tensor0SModel 1 Real E)) ∞
        (fun p : M × Real =>
          (⟨p.1, W p.2 p.1⟩ :
            Bundle.TotalSpace (Tensor0SModel 1 Real E)
              (fun y : M => Tensor0SSpace 1 I y))) ∧
      U clock.time x = U₀ ∧
      (∀ Z : TangentSpace I x,
        W clock.time x (fun _ : Fin 1 => Z) = W₀ Z) ∧
      let q := fun r y => testQuadratic S clock U_tensor W r y +
          (a r / (r - clock.origin)) *
            (h y * normSq0S (I := I) (S.base.metric r) y 1 (W r y)) +
          psi r *
            normSq0S (I := I) (S.base.metric r) y 2 (U_tensor r y)
      HasDerivAt (fun r : Real => q r x)
          (deriv (fun r : Real => q r x) clock.time) clock.time ∧
        deriv (fun r : Real => q r x) clock.time -
            laplacianAt (I := I) (flowG (I := I) S) clock.time
              (q clock.time) x =
          perturbedBlockReaction S clock basis
            (fun i j => U₀ ![basis i, basis j])
            (fun i => W₀ (basis i))
            (a clock.time * h x) (psi clock.time)
            (a' * h x - a clock.time * laplacianAt (flowG S) clock.time h x) psi' := by
  classical
  have hmc : IsMetricCompatible (I := I)
      (metricCov (I := I) (M := M) (S.base.metric clock.time))
      (S.base.metric clock.time) := by
    simpa [metricCov] using
      leviCivitaConnectionOfMetric_isMetricCompatible
        (I := I) (S.base.metric clock.time)
  obtain ⟨U, U_tensor, W, hU_tensor, hUjoint, hWjoint, hUvalue, hWvalue,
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
  have hphi : ContMDiffAt I 𝓘(Real, Real) 2 (fun y => a clock.time * h y) x :=
    contMDiffAt_const.mul ((hh x).of_le (by simp))
  have hexact := hamilton_perturbed_harnack_block_exact_evolution_of_phi
    (I := I) S hS clock ht x basis horth U_tensor W hUskew hDW hDU'
    hUtime hWtime (T := Set.univ) uniqueDiffWithinAt_univ
    (fun r y => a r * h y) psi (a' * h x) psi'
    (ha.mul_const (h x)).hasDerivWithinAt hpsi.hasDerivWithinAt hphi
  have hlap : laplacianAt (I := I) (flowG S) clock.time (fun y => a clock.time * h y) x =
      a clock.time * laplacianAt (I := I) (flowG S) clock.time h x :=
    laplacianAt_smul (I := I) (flowG S) clock.time (a clock.time)
      (hh.mdifferentiable (by simp))
      (gradientFun_mdiffAt (I := I) (S.base.metric clock.time) hh x)
  have hscale (a b c d : Real) : a * b / c * d = a / c * (b * d) := by ring
  have hUcomp (i j : Fin n) :
      U_tensor clock.time x (vec2 (I := I) (basis i) (basis j)) =
        U₀ ![basis i, basis j] := by
    rw [← hU_tensor clock.time x, hUvalue]
    simp only [HamiltonHarnackTwoForm.toTensor0S_apply]
    congr 1
    funext k
    fin_cases k <;> rfl
  refine ⟨U, U_tensor, W, hU_tensor, hUjoint, hWjoint, hUvalue, hWvalue, ?_⟩
  have hq : perturbedTestQuadratic S clock U_tensor W (fun r y => a r * h y) psi =
      fun r y => testQuadratic S clock U_tensor W r y + (a r / (r - clock.origin)) *
        (h y * normSq0S (S.base.metric r) y 1 (W r y)) +
        psi r * normSq0S (S.base.metric r) y 2 (U_tensor r y) := by
    funext r y
    rw [perturbedTestQuadratic, hscale]
  simpa only [hq, hUcomp, hWvalue, hlap, derivWithin_univ, hasDerivWithinAt_univ]
    using hexact

end DifferentialGeometry.PDE.RicciFlow
