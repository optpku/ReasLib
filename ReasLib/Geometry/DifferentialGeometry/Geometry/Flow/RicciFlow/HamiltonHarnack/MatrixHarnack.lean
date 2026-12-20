/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Matrix.CompactLevel
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.Matrix.Support
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.AncientLimit
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Shi.Restriction
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Restriction
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.MaximumPrinciple.RankOneSupport
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Completeness.Basic
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Restriction.Completeness
import Mathlib.Topology.Connected.LocallyConnected

/-! # Hamilton's matrix Harnack inequality -/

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

private theorem exists_hamiltonPerturbedHarnackQuadraticAt_pos_on_connected_slab
    [I.Boundaryless] [NeZero (Module.finrank Real E)]
    [T2Space (TangentBundle I M)] [ConnectedSpace M]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {alphaMinus origin stop C : Real}
    (hbuffer : alphaMinus < origin)
    (horiginStop : origin < stop)
    (hslab : Set.Icc alphaMinus stop ⊆ D.carrier)
    (hreg : Set.Ioc alphaMinus stop ⊆ D.regular)
    (hcomplete : RiemannianMetricComplete
      (I := I) (S.base.metric alphaMinus))
    (hC : 0 ≤ C)
    (hcurv : ∀ t ∈ Set.Icc alphaMinus stop, ∀ x : M,
      normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) ≤ C)
    (hR : ∀ t ∈ Set.Icc origin stop, ∀ x : M,
      metricAlgebraicCurvatureTensorAt
        (I := I) (M := M) (S.base.metric t) x ∈
          algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    ∃ h : M → Real, ∃ barrierA barrierB kappa epsilon0 : Real,
      0 < epsilon0 ∧ ∀ epsilon ∈ Set.Ioc (0 : Real) epsilon0,
          ∀ t, ∀ ht : t ∈ Set.Ioc origin stop, ∀ x : M,
            ∀ U : HamiltonHarnackTwoForm (TangentSpace I x),
            ∀ W : Tensor0SSpace 1 I x, (U, W) ≠ 0 →
              0 < hamiltonPerturbedHarnackQuadraticAt (I := I) S
                ⟨origin, t, ht.1⟩
                (hamiltonBarrierPhi epsilon barrierA origin h t x)
                (hamiltonBarrierPsi kappa epsilon barrierB origin t) x U W := by
  obtain ⟨reactionK, reactionB, reactionC, hreactionK, _hreactionB,
      hreactionC, hReactionB, hReactionCphi, hReactionCpsiW,
      hReactionCpsiU, hderiv⟩ :=
    exists_hamiltonPerturbedBlock_slab_control
      (I := I) S hS hbuffer horiginStop.le hslab hreg hcomplete hC hcurv
  have hsec : ∀ x : M, metricRm04At (I := I) (S.base.metric origin) x ∈
      tensor04SectionalNonnegativeCone (I := I) (M := M) := by
    intro x
    exact algebraicCurvatureOperatorNonnegativeCone_le_sectionalNonnegativeCone
      (hR origin ⟨le_rfl, horiginStop.le⟩ x)
  obtain ⟨h, hcont, hproper, hh, Ch, hCh, hsupport⟩ :=
    exists_proper_exhaustion_with_gradient_laplacian_bound_on_slab
      (I := I) S hS hbuffer horiginStop hslab hreg hcomplete hC hcurv hsec
  obtain ⟨barrierA, barrierB, kappa, hkappa, hCA, hCB, hsmall⟩ :=
    exists_hamilton_barrier_parameters
      (S := stop - origin) hreactionC (zero_le_one.trans hCh)
  have hbarrierA : 0 ≤ barrierA := by linarith
  have hbarrierB : 0 ≤ barrierB := by linarith
  let epsilon0 :=
    (kappa * Real.exp (barrierB * (stop - origin)))⁻¹
  have hepsilon0 : 0 < epsilon0 := by
    dsimp only [epsilon0]
    positivity
  refine ⟨h, barrierA, barrierB, kappa, epsilon0, hepsilon0, ?_⟩
  intro epsilon hepsilon
  have hpsi1 : ∀ t ∈ Set.Ioc origin stop,
      hamiltonBarrierPsi kappa epsilon barrierB origin t ≤ 1 := by
    intro t ht
    have hexp : Real.exp (barrierB * (t - origin)) ≤
        Real.exp (barrierB * (stop - origin)) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 origin) hbarrierB
    have hfactor : 0 ≤ kappa * epsilon :=
      (mul_pos hkappa hepsilon.1).le
    calc
      hamiltonBarrierPsi kappa epsilon barrierB origin t =
          kappa * epsilon * Real.exp (barrierB * (t - origin)) := rfl
      _ ≤ kappa * epsilon * Real.exp (barrierB * (stop - origin)) :=
        mul_le_mul_of_nonneg_left hexp hfactor
      _ ≤ kappa * epsilon0 * Real.exp (barrierB * (stop - origin)) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hepsilon.2 hkappa.le)
          (Real.exp_nonneg _)
      _ = 1 := by
        dsimp only [epsilon0]
        field_simp
  obtain ⟨eta, K, heta, hetaStop, hK, hearly, htail⟩ :=
    exists_hamiltonPerturbedHarnackQuadratic_barrier_localization
      (I := I) S hS hbuffer horiginStop hslab hreg hcomplete hC hcurv hR
      hbarrierA hbarrierB hkappa hepsilon.1 h hproper hh
  let phi : Real → M → Real :=
    hamiltonBarrierPhi epsilon barrierA origin h
  let psi : Real → Real :=
    hamiltonBarrierPsi kappa epsilon barrierB origin
  let gRef : SmoothRiemannianMetric I M := S.base.metric origin
  let L : Set (HarnackCarrierTotal (E := E) (I := I) (M := M)) :=
    {z | z.proj ∈ K ∧
      harnackCarrierNormSq (E := E) (I := I) (M := M) gRef z = 1}
  have hrepresentatives :=
    hamiltonPerturbedHarnackQuadraticValue_compact_representatives
      (E := E) (I := I) (M := M) S origin stop eta phi psi gRef K
      heta hK (by simpa only [phi, psi] using hearly)
        (by simpa only [phi, psi] using htail)
  have hL : IsCompact L := by
    simpa only [L] using hrepresentatives.1
  have hearlyValue : ∀ t, t ∈ Set.Ioc origin (origin + eta) →
      ∀ x : M, ∀ z : HarnackCarrierFiber (E := E) (I := I) (M := M) x,
        0 < hamiltonPerturbedHarnackQuadraticValue
          (E := E) (I := I) (M := M) S origin phi psi t x z := by
    simpa only [L] using hrepresentatives.2.1
  have hrepresent : ∀ t, t ∈ Set.Icc (origin + eta) stop →
      ∀ z : HarnackCarrierTotal (E := E) (I := I) (M := M),
        hamiltonPerturbedHarnackQuadraticValue
            (E := E) (I := I) (M := M) S origin phi psi
              t z.proj z.2 ≤ 0 →
          ∃ w, w ∈ L ∧
            hamiltonPerturbedHarnackQuadraticValue
                (E := E) (I := I) (M := M) S origin phi psi
                  t w.proj w.2 ≤ 0 ∧
              (hamiltonPerturbedHarnackQuadraticValue
                    (E := E) (I := I) (M := M) S origin phi psi
                      t z.proj z.2 < 0 →
                hamiltonPerturbedHarnackQuadraticValue
                    (E := E) (I := I) (M := M) S origin phi psi
                      t w.proj w.2 < 0) := by
    simpa only [L] using hrepresentatives.2.2
  have htimeReg : Set.Icc (origin + eta) stop ⊆ D.regular := by
    intro t ht
    apply hreg
    constructor
    · exact hbuffer.trans
        ((lt_add_of_pos_right origin heta).trans_le ht.1)
    · exact ht.2
  have hregOrigin : Set.Ioc origin stop ⊆ D.regular := by
    intro t ht
    exact hreg ⟨hbuffer.trans ht.1, ht.2⟩
  have horiginTime : ∀ t ∈ Set.Icc (origin + eta) stop, origin < t := by
    intro t ht
    exact (lt_add_of_pos_right origin heta).trans_le ht.1
  have hphiContinuous : Continuous
      (fun q : {t : Real // t ∈ Set.Icc (origin + eta) stop} × M =>
        phi q.1.1 q.2) := by
    simpa only [phi] using hamiltonBarrierPhi_continuous
      epsilon barrierA origin h hcont
  have hpsiContinuous : Continuous
      (fun t : {t : Real // t ∈ Set.Icc (origin + eta) stop} => psi t.1) := by
    simpa only [psi] using hamiltonBarrierPsi_continuous
      kappa epsilon barrierB origin
  have hcontinuous : ContinuousOn
      (fun q : Real × HarnackCarrierTotal (E := E) (I := I) (M := M) =>
        hamiltonPerturbedHarnackQuadraticValue
          (E := E) (I := I) (M := M) S origin phi psi
            q.1 q.2.proj q.2.2)
      (Set.Icc (origin + eta) stop ×ˢ L) := by
    simpa only [L] using
      hamiltonPerturbedHarnackQuadraticValue_continuousOn_compact_level
        (E := E) (I := I) (M := M) S hS origin htimeReg horiginTime
          phi psi hphiContinuous hpsiContinuous gRef K
  have hmetricCompatible : ∀ t,
      IsMetricCompatible (I := I)
        (LeviCivita (I := I) (S.base.metric t)) (S.base.metric t) := by
    intro t
    simpa only [LeviCivita] using
      (leviCivitaConnectionOfMetric_isMetricCompatible
        (I := I) (S.base.metric t))
  have hstrictSupport : ∀ t, t ∈ Set.Ioc (origin + eta) stop →
      (∀ x z, 0 ≤ hamiltonPerturbedHarnackQuadraticValue
        (E := E) (I := I) (M := M) S origin phi psi t x z) →
      ∀ x z, hamiltonPerturbedHarnackQuadraticValue
          (E := E) (I := I) (M := M) S origin phi psi t x z = 0 →
        ∃ (extension : Real → ∀ y,
            HarnackCarrierFiber (E := E) (I := I) (M := M) y)
          (f : Real → M → Real) (timeDeriv : Real),
          extension t x = z ∧
          f t x = hamiltonPerturbedHarnackQuadraticValue
            (E := E) (I := I) (M := M) S origin phi psi
              t x (extension t x) ∧
          (∀ᶠ p in nhdsWithin (t, x)
              (Set.Ioc origin stop ×ˢ Set.univ),
            hamiltonPerturbedHarnackQuadraticValue
              (E := E) (I := I) (M := M) S origin phi psi
                p.1 p.2 (extension p.1 p.2) ≤ f p.1 p.2) ∧
          HasDerivWithinAt (fun s : Real => f s x) timeDeriv
            (Set.Ioc origin stop) t ∧
          MDifferentiableAt I 𝓘(Real, Real) (f t) x ∧
          (∀ᶠ y in nhds x,
            MDifferentiableAt I 𝓘(Real, Real) (f t) y) ∧
          MDiffAt (T% fun y : M =>
            gradientFun (I := I) (S.base.metric t) (f t) y) x ∧
          0 < timeDeriv - laplacian (I := I)
            (LeviCivita (I := I) (S.base.metric t))
              (S.base.metric t) (f t) x := by
    intro t ht hnonnegative x z hnull
    have htorigin : origin < t :=
      (lt_add_of_pos_right origin heta).trans ht.1
    have htOrigin : t ∈ Set.Ioc origin stop := ⟨htorigin, ht.2⟩
    have htClosed : t ∈ Set.Icc origin stop := ⟨htorigin.le, ht.2⟩
    have helapsed : t - origin ≤ stop - origin :=
      sub_le_sub_right ht.2 origin
    obtain ⟨U, hU, hxU, hbar, hbarSmooth, hbarEq, hbarUpper,
        _hbarGrad, hbarLap⟩ := hsupport t htClosed x
    apply exists_hamiltonPerturbedHarnackQuadraticValue_strict_support
      (I := I) (reactionK := reactionK) (S0 := stop - origin)
      (reactionB := reactionB) (reactionC := reactionC)
      (Ch := Ch) (barrierA := barrierA) (barrierB := barrierB)
      (kappa := kappa) (epsilon := epsilon)
      S hS htOrigin hregOrigin (sub_nonneg.mpr horiginStop.le) helapsed
      (fun k hk y => hderiv k hk t htClosed y)
      hReactionB hReactionCphi hReactionCpsiW hReactionCpsiU hCA hCB
      hkappa hepsilon.1 hsmall (hpsi1 t htOrigin)
      h hh x hU hxU hbar hbarSmooth hbarEq hbarUpper hbarLap
      (by simpa only [phi, psi] using hnonnegative) z
      (by simpa only [phi, psi] using hnull)
  have hpositive :=
    DifferentialGeometry.Analysis.Parabolic.strict_rank_one_support_of_compact_representatives
      (I := I)
      (fun t => LeviCivita (I := I) (S.base.metric t))
      (fun t => S.base.metric t)
      (fun t x z => hamiltonPerturbedHarnackQuadraticValue
        (E := E) (I := I) (M := M) S origin phi psi t x z)
      origin stop eta L heta hL hcontinuous hearlyValue hrepresent
      hmetricCompatible hstrictSupport
  intro t ht x U W hne
  have hvalue := hpositive t ht x (U, W)
  rw [hamiltonPerturbedHarnackQuadraticValue_of_ne_zero
    S origin phi psi t ht.1 x (U, W) hne] at hvalue
  simpa only [phi, psi] using hvalue

private theorem hamiltonHarnackQuadraticAt_nonneg_on_connected_slab
    [I.Boundaryless] [NeZero (Module.finrank Real E)]
    [T2Space (TangentBundle I M)] [ConnectedSpace M]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {alphaMinus origin stop C : Real}
    (hbuffer : alphaMinus < origin)
    (horiginStop : origin < stop)
    (hslab : Set.Icc alphaMinus stop ⊆ D.carrier)
    (hreg : Set.Ioc alphaMinus stop ⊆ D.regular)
    (hcomplete : RiemannianMetricComplete
      (I := I) (S.base.metric alphaMinus))
    (hC : 0 ≤ C)
    (hcurv : ∀ t ∈ Set.Icc alphaMinus stop, ∀ x : M,
      normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) ≤ C)
    (hR : ∀ t ∈ Set.Icc origin stop, ∀ x : M,
      metricAlgebraicCurvatureTensorAt
        (I := I) (M := M) (S.base.metric t) x ∈
          algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    ∀ t, ∀ ht : t ∈ Set.Ioc origin stop, ∀ x : M,
      ∀ U : HamiltonHarnackTwoForm (TangentSpace I x),
      ∀ W : Tensor0SSpace 1 I x,
        0 ≤ hamiltonHarnackQuadraticAt (I := I) S
          ⟨origin, t, ht.1⟩ x U W := by
  obtain ⟨h, barrierA, barrierB, kappa, epsilon0, hepsilon0, hpositive⟩ :=
    exists_hamiltonPerturbedHarnackQuadraticAt_pos_on_connected_slab
      (I := I) S hS hbuffer horiginStop hslab hreg hcomplete hC hcurv hR
  intro t ht x U W
  by_cases hne : (U, W) = 0
  · have hU : U = 0 := congrArg Prod.fst hne
    have hW : W = 0 := congrArg Prod.snd hne
    rw [hU, hW]
    have hscale := hamiltonHarnackQuadraticAt_smul
      (I := I) S ⟨origin, t, ht.1⟩ x 0 U W
    have hzero : hamiltonHarnackQuadraticAt
        (I := I) S ⟨origin, t, ht.1⟩ x 0 0 = 0 := by
      simpa using hscale
    exact hzero.ge
  let q0 := hamiltonHarnackQuadraticAt
    (I := I) S ⟨origin, t, ht.1⟩ x U W
  let coefficient :=
    Real.exp (barrierA * (t - origin)) * h x / (t - origin) *
        normSq0S (I := I) (S.base.metric t) x 1 W +
      kappa * Real.exp (barrierB * (t - origin)) *
        normSq0S (I := I) (S.base.metric t) x 2 U.toTensor0S
  let epsilon : Nat → Real := fun n => epsilon0 * (1 / (n + 1 : Real))
  have hepsilon : Filter.Tendsto epsilon Filter.atTop (nhds 0) := by
    simpa only [epsilon, mul_zero] using
      (tendsto_const_nhds.mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := Real)))
  have hlimit : Filter.Tendsto
      (fun n => hamiltonPerturbedHarnackQuadraticAt (I := I) S
        ⟨origin, t, ht.1⟩
        (hamiltonBarrierPhi (epsilon n) barrierA origin h t x)
        (hamiltonBarrierPsi kappa (epsilon n) barrierB origin t) x U W)
      Filter.atTop (nhds q0) := by
    have hraw : Filter.Tendsto
        (fun n => q0 + epsilon n * coefficient) Filter.atTop (nhds q0) := by
      simpa using
        ((tendsto_const_nhds (x := q0)).add (hepsilon.mul_const coefficient))
    refine hraw.congr' (Filter.Eventually.of_forall fun n => ?_)
    simp only [hamiltonPerturbedHarnackQuadraticAt, hamiltonBarrierPhi,
      hamiltonBarrierPsi, HarnackClock.elapsed, q0, coefficient]
    ring
  have hnonnegative : ∀ n : Nat, 0 ≤
      hamiltonPerturbedHarnackQuadraticAt (I := I) S
        ⟨origin, t, ht.1⟩
        (hamiltonBarrierPhi (epsilon n) barrierA origin h t x)
        (hamiltonBarrierPsi kappa (epsilon n) barrierB origin t) x U W := by
    intro n
    have hepsilonPos : 0 < epsilon n := by
      dsimp only [epsilon]
      positivity
    have hepsilonLe : epsilon n ≤ epsilon0 := by
      dsimp only [epsilon]
      have hfrac : (1 / (n + 1 : Real)) ≤ 1 := by
        apply (div_le_one (by positivity : 0 < (n + 1 : Real))).2
        norm_num
      exact mul_le_of_le_one_right hepsilon0.le hfrac
    exact (hpositive (epsilon n) ⟨hepsilonPos, hepsilonLe⟩
      t ht x U W hne).le
  exact ge_of_tendsto hlimit (Filter.Eventually.of_forall hnonnegative)

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] in
private def restrictOpenTangentEquiv
    (O : TopologicalSpace.Opens M) (x : O) :
    TangentSpace I x ≃L[Real] TangentSpace I (x : M) :=
  (tangentSpaceModelContinuousLinearEquiv (I := I) x).trans
    (tangentSpaceModelContinuousLinearEquiv (I := I) (x : M)).symm

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] in
private theorem restrictOpenTangentEquiv_apply
    (O : TopologicalSpace.Opens M) (x : O) (V : TangentSpace I x) :
    restrictOpenTangentEquiv (I := I) O x V = V := by
  apply (tangentSpaceModelContinuousLinearEquiv (I := I) (x : M)).injective
  change tangentSpaceModelContinuousLinearEquiv (I := I) (x : M)
      ((tangentSpaceModelContinuousLinearEquiv (I := I) (x : M)).symm
        (tangentSpaceModelContinuousLinearEquiv (I := I) x V)) =
    tangentSpaceModelContinuousLinearEquiv (I := I) (x : M) V
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact (tangentSpaceModelContinuousLinearEquiv_apply (I := I) x V).trans
    (tangentSpaceModelContinuousLinearEquiv_apply (I := I) (x : M) V).symm

omit [FiniteDimensional Real E] [CompleteSpace E] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] in
private theorem restrictOpenTangentEquiv_symm_apply
    (O : TopologicalSpace.Opens M) (x : O) (V : TangentSpace I (x : M)) :
    (restrictOpenTangentEquiv (I := I) O x).symm V = V := by
  exact (restrictOpenTangentEquiv_apply (I := I) O x
    ((restrictOpenTangentEquiv (I := I) O x).symm V)).symm.trans
      ((restrictOpenTangentEquiv (I := I) O x).apply_symm_apply V)

omit [SigmaCompactSpace M] in
private theorem hamiltonPAt_restrictOpen
    [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (O : TopologicalSpace.Opens M)
    [T2Space O] [BoundarylessManifold I O]
    [IsManifold I 1 O] [IsManifold I 2 O]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) O]
    (x : O) (A B C : TangentSpace I (x : M)) :
    hamiltonPAt (I := I) (g.restrictOpen (I := I) O) x
        ![(restrictOpenTangentEquiv (I := I) O x).symm A,
          (restrictOpenTangentEquiv (I := I) O x).symm B,
          (restrictOpenTangentEquiv (I := I) O x).symm C] =
      hamiltonPAt (I := I) g (x : M) ![A, B, C] := by
  let eM := restrictOpenTangentEquiv (I := I) O x
  change hamiltonPAt (I := I) (g.restrictOpen (I := I) O) x
      ![eM.symm A, eM.symm B, eM.symm C] =
    hamiltonPAt (I := I) g (x : M) ![A, B, C]
  have hABC := DifferentialGeometry.CheegerGromovCompactness.ricCovTower_restrictOpen
    (I := I) g O 1 x ![eM.symm A, eM.symm B, eM.symm C]
  have hBAC := DifferentialGeometry.CheegerGromovCompactness.ricCovTower_restrictOpen
    (I := I) g O 1 x ![eM.symm B, eM.symm A, eM.symm C]
  have hABC' : DifferentialGeometry.CheegerGromovCompactness.ricCovTower
        (I := I) (g.restrictOpen (I := I) O)
        (g.restrictOpen (I := I) O) 1 x
          ![eM.symm A, eM.symm B, eM.symm C] =
      DifferentialGeometry.CheegerGromovCompactness.ricCovTower
        (I := I) g g 1 (x : M) ![A, B, C] := by
    calc
      _ = DifferentialGeometry.CheegerGromovCompactness.ricCovTower
          (I := I) g g 1 (x : M)
            ![eM.symm A, eM.symm B, eM.symm C] := hABC
      _ = _ := by congr 1
  have hBAC' : DifferentialGeometry.CheegerGromovCompactness.ricCovTower
        (I := I) (g.restrictOpen (I := I) O)
        (g.restrictOpen (I := I) O) 1 x
          ![eM.symm B, eM.symm A, eM.symm C] =
      DifferentialGeometry.CheegerGromovCompactness.ricCovTower
        (I := I) g g 1 (x : M) ![B, A, C] := by
    calc
      _ = DifferentialGeometry.CheegerGromovCompactness.ricCovTower
          (I := I) g g 1 (x : M)
            ![eM.symm B, eM.symm A, eM.symm C] := hBAC
      _ = _ := by congr 1
  have hswapO :
      (fun i => ![eM.symm A, eM.symm B, eM.symm C]
        ((Equiv.swap (0 : Fin 3) 1) i)) =
        ![eM.symm B, eM.symm A, eM.symm C] := by
    funext i
    fin_cases i <;> rfl
  have hswapM :
      (fun i => ![A, B, C] ((Equiv.swap (0 : Fin 3) 1) i)) =
        ![B, A, C] := by
    funext i
    fin_cases i <;> rfl
  unfold hamiltonPAt hamiltonP
  simp only [Tensor0SSpace.sub_apply, Tensor0SSpace.domDomCongr_apply]
  rw [hswapO, hswapM]
  simpa [DifferentialGeometry.CheegerGromovCompactness.ricCovTower,
    DifferentialGeometry.CheegerGromovCompactness.iterCov, metricNablaRic,
    metricRicci, metricCov, DifferentialGeometry.CheegerGromovCompactness.covStep] using
    congrArg₂ (fun p q : Real => p - q) hABC' hBAC'

omit [SigmaCompactSpace M] in
private theorem metricNabla2Ric_restrictOpen
    [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (O : TopologicalSpace.Opens M)
    [T2Space O] [BoundarylessManifold I O]
    [IsManifold I 1 O] [IsManifold I 2 O]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) O]
    (x : O) (A B C D : TangentSpace I (x : M)) :
    metricNabla2Ric (I := I) (M := O) (g.restrictOpen (I := I) O) x
        ![(restrictOpenTangentEquiv (I := I) O x).symm A,
          (restrictOpenTangentEquiv (I := I) O x).symm B,
          (restrictOpenTangentEquiv (I := I) O x).symm C,
          (restrictOpenTangentEquiv (I := I) O x).symm D] =
      metricNabla2Ric (I := I) (M := M) g (x : M) ![A, B, C, D] := by
  let eM := restrictOpenTangentEquiv (I := I) O x
  have h := DifferentialGeometry.CheegerGromovCompactness.ricCovTower_restrictOpen
    (I := I) g O 2 x ![eM.symm A, eM.symm B, eM.symm C, eM.symm D]
  have hleft : metricNabla2Ric (I := I) (M := O)
      (g.restrictOpen (I := I) O) x
        ![eM.symm A, eM.symm B, eM.symm C, eM.symm D] =
      DifferentialGeometry.CheegerGromovCompactness.ricCovTower
        (I := I) (g.restrictOpen (I := I) O)
          (g.restrictOpen (I := I) O) 2 x
            ![eM.symm A, eM.symm B, eM.symm C, eM.symm D] := by rfl
  have hright : metricNabla2Ric (I := I) (M := M) g (x : M)
        ![A, B, C, D] =
      DifferentialGeometry.CheegerGromovCompactness.ricCovTower
        (I := I) g g 2 (x : M) ![A, B, C, D] := by rfl
  rw [hleft, hright]
  calc
    _ = DifferentialGeometry.CheegerGromovCompactness.ricCovTower
        (I := I) g g 2 (x : M)
          ![eM.symm A, eM.symm B, eM.symm C, eM.symm D] := h
    _ = _ := by congr 1

omit [SigmaCompactSpace M] in
private theorem metricRm04_restrictOpen
    (g : SmoothRiemannianMetric I M) (O : TopologicalSpace.Opens M)
    [T2Space O] [IsManifold I 1 O]
    (x : O) (A B C D : TangentSpace I (x : M)) :
    metricRm04 (I := I) (M := O) (g.restrictOpen (I := I) O) x
        ![(restrictOpenTangentEquiv (I := I) O x).symm A,
          (restrictOpenTangentEquiv (I := I) O x).symm B,
          (restrictOpenTangentEquiv (I := I) O x).symm C,
          (restrictOpenTangentEquiv (I := I) O x).symm D] =
      metricRm04 (I := I) (M := M) g (x : M) ![A, B, C, D] := by
  let eM := restrictOpenTangentEquiv (I := I) O x
  have hrestrict : metricRm04 (I := I) (M := O)
        (g.restrictOpen (I := I) O) x
          ![eM.symm A, eM.symm B, eM.symm C, eM.symm D] =
      metricRm04 (I := I) (M := M) g (x : M)
        ![eM.symm A, eM.symm B, eM.symm C, eM.symm D] := by
    have hraw := DifferentialGeometry.CheegerGromovCompactness.metricRm04_restrictOpen_eval
      (I := I) g O x ![eM.symm A, eM.symm B, eM.symm C, eM.symm D]
    simp only [mfderiv_subtype_val_apply (I := I) O x] at hraw
    exact hraw.trans (congrArg (metricRm04 (I := I) (M := M) g (x : M))
      (by funext i; rfl))
  calc
    _ = metricRm04 (I := I) (M := M) g (x : M)
        ![eM.symm A, eM.symm B, eM.symm C, eM.symm D] := hrestrict
    _ = _ := by
      apply congrArg (metricRm04 (I := I) (M := M) g (x : M))
      funext i
      fin_cases i <;>
        apply restrictOpenTangentEquiv_symm_apply

omit [SigmaCompactSpace M] in
private theorem metricRicci_restrictOpen
    [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (O : TopologicalSpace.Opens M)
    [T2Space O] [BoundarylessManifold I O]
    [IsManifold I 1 O]
    (x : O) (A B : TangentSpace I (x : M)) :
    metricRicci (I := I) (M := O) (g.restrictOpen (I := I) O) x
        ![(restrictOpenTangentEquiv (I := I) O x).symm A,
          (restrictOpenTangentEquiv (I := I) O x).symm B] =
      metricRicci (I := I) (M := M) g (x : M) ![A, B] := by
  let eM := restrictOpenTangentEquiv (I := I) O x
  have hrestrict : metricRicci (I := I) (M := O)
        (g.restrictOpen (I := I) O) x ![eM.symm A, eM.symm B] =
      metricRicci (I := I) (M := M) g (x : M)
        ![eM.symm A, eM.symm B] := by
    have hraw := DifferentialGeometry.CheegerGromovCompactness.metricRicci_restrictOpen_eval
      (I := I) g O x ![eM.symm A, eM.symm B]
    simp only [mfderiv_subtype_val_apply (I := I) O x] at hraw
    exact hraw.trans (congrArg (metricRicci (I := I) (M := M) g (x : M))
      (by funext i; rfl))
  calc
    _ = metricRicci (I := I) (M := M) g (x : M)
        ![eM.symm A, eM.symm B] := hrestrict
    _ = _ := by
      apply congrArg (metricRicci (I := I) (M := M) g (x : M))
      funext i
      fin_cases i <;>
        apply restrictOpenTangentEquiv_symm_apply

omit [SigmaCompactSpace M] in
private theorem hamiltonHarnackQuadraticAt_restrictOpen
    [BoundarylessManifold I M]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (O : TopologicalSpace.Opens M)
    [SigmaCompactSpace O] [T2Space O] [BoundarylessManifold I O]
    [IsManifold I 1 O] [IsManifold I 2 O]
    [IsManifold I ((∞ : WithTop ℕ∞) + 1) O]
    (clock : HarnackClock) (ht : clock.time ∈ D.regular) (x : O)
    (U : HamiltonHarnackTwoForm (TangentSpace I (x : M)))
    (W : Tensor0SSpace 1 I (x : M)) :
    let eM := restrictOpenTangentEquiv (I := I) O x
    let UO : HamiltonHarnackTwoForm (TangentSpace I x) :=
      U.compContinuousLinearMap eM.toContinuousLinearMap
    let WO : Tensor0SSpace 1 I x :=
      W.compContinuousLinearMap (fun _ => eM.toContinuousLinearMap)
    hamiltonHarnackQuadraticAt (I := I)
        (DifferentialGeometry.CheegerGromovCompactness.solutionOnRestrictOpen
          (I := I) S O) clock x UO WO =
      hamiltonHarnackQuadraticAt (I := I) S clock (x : M) U W := by
  dsimp only
  let eM := restrictOpenTangentEquiv (I := I) O x
  let UO : HamiltonHarnackTwoForm (TangentSpace I x) :=
    U.compContinuousLinearMap eM.toContinuousLinearMap
  let WO : Tensor0SSpace 1 I x :=
    W.compContinuousLinearMap (fun _ => eM.toContinuousLinearMap)
  let SO := DifferentialGeometry.CheegerGromovCompactness.solutionOnRestrictOpen
    (I := I) S O
  have hSO : IsSolutionOn (I := I) SO :=
    DifferentialGeometry.CheegerGromovCompactness.isSolutionOn_restrictOpen
      (I := I) S hS O
  obtain ⟨basisM, horthM⟩ := exists_orthonormal_basis
    (I := I) (M := M) (S.base.metric clock.time) (x : M)
  let basisO := basisM.map eM.symm.toLinearEquiv
  have hbasisO (a) : basisO a = eM.symm (basisM a) := by
    rfl
  have horthO : ∀ i j,
      (SO.base.metric clock.time).inner x (basisO i) (basisO j) =
        if i = j then (1 : Real) else 0 := by
    intro i j
    change (S.base.metric clock.time).inner (x : M)
      (eM.symm (basisM i)) (eM.symm (basisM j)) = _
    rw [restrictOpenTangentEquiv_symm_apply,
      restrictOpenTangentEquiv_symm_apply]
    exact horthM i j
  have hinvM : MetricInverseInBasis (I := I) (M := M)
      (S.base.metric clock.time) (x : M) basisM
        (identityInvMetric
          (Idx := Fin (Module.finrank Real (TangentSpace I (x : M))))) :=
    metricInverseInBasis_of_orthonormal (I := I) (M := M)
      (S.base.metric clock.time) basisM horthM
  have hinvO : MetricInverseInBasis (I := I) (M := O)
      (SO.base.metric clock.time) x basisO
        (identityInvMetric
          (Idx := Fin (Module.finrank Real (TangentSpace I (x : M))))) :=
    metricInverseInBasis_of_orthonormal (I := I) (M := O)
      (SO.base.metric clock.time) basisO horthO
  have hquadraticO := hamiltonHarnackQuadraticAt_eq_hamiltonBlockQuadratic
    (I := I) SO clock x UO WO basisO hinvO
  have hquadraticM := hamiltonHarnackQuadraticAt_eq_hamiltonBlockQuadratic
    (I := I) S clock (x : M) U W basisM hinvM
  have hK (a b c d : Fin (Module.finrank Real (TangentSpace I (x : M)))) :
      tensor04StandardAt (I := I) (M := O) (SO.base.rm04 clock.time x)
          (basisO a) (basisO b) (basisO d) (basisO c) =
        tensor04StandardAt (I := I) (M := M) (S.base.rm04 clock.time (x : M))
          (basisM a) (basisM b) (basisM d) (basisM c) := by
    change metricRm04 (I := I) (M := O)
        ((S.base.metric clock.time).restrictOpen (I := I) O) x
          (vec4 (basisO a) (basisO b) (basisO d) (basisO c)) =
      metricRm04 (I := I) (M := M) (S.base.metric clock.time) (x : M)
        (vec4 (basisM a) (basisM b) (basisM d) (basisM c))
    have hvecO : vec4 (basisO a) (basisO b) (basisO d) (basisO c) =
        ![basisO a, basisO b, basisO d, basisO c] := by
      funext i
      fin_cases i <;> rfl
    have hvecM : vec4 (basisM a) (basisM b) (basisM d) (basisM c) =
        ![basisM a, basisM b, basisM d, basisM c] := by
      funext i
      fin_cases i <;> rfl
    rw [hvecO, hvecM]
    simpa only [hbasisO] using metricRm04_restrictOpen
      (I := I) (S.base.metric clock.time) O x
        (basisM a) (basisM b) (basisM d) (basisM c)
  have hP (a b c : Fin (Module.finrank Real (TangentSpace I (x : M)))) :
      hamiltonPAt (I := I) (SO.base.metric clock.time) x
          ![basisO a, basisO b, basisO c] =
        hamiltonPAt (I := I) (S.base.metric clock.time) (x : M)
          ![basisM a, basisM b, basisM c] := by
    change hamiltonPAt (I := I)
        ((S.base.metric clock.time).restrictOpen (I := I) O) x
          ![basisO a, basisO b, basisO c] =
      hamiltonPAt (I := I) (S.base.metric clock.time) (x : M)
        ![basisM a, basisM b, basisM c]
    simpa only [hbasisO] using hamiltonPAt_restrictOpen
      (I := I) (S.base.metric clock.time) O x
        (basisM a) (basisM b) (basisM c)
  have hM (a b : Fin (Module.finrank Real (TangentSpace I (x : M)))) :
      hamiltonMAt (I := I) clock (SO.base.metric clock.time) x
          ![basisO a, basisO b] =
        hamiltonMAt (I := I) clock (S.base.metric clock.time) (x : M)
          ![basisM a, basisM b] := by
    have hvecO : vec2 (basisO a) (basisO b) = ![basisO a, basisO b] := by
      funext i
      fin_cases i <;> rfl
    have hvecM : vec2 (basisM a) (basisM b) = ![basisM a, basisM b] := by
      funext i
      fin_cases i <;> rfl
    change hamiltonMAt (I := I) clock (SO.family.metric clock.time) x
        ![basisO a, basisO b] =
      hamiltonMAt (I := I) clock (S.family.metric clock.time) (x : M)
        ![basisM a, basisM b]
    rw [← hvecO, ← hvecM,
      hamiltonMAt_apply_basis (I := I) SO hSO clock ht x basisO
        (identityInvMetric
          (Idx := Fin (Module.finrank Real (TangentSpace I (x : M))))) hinvO a b,
      hamiltonMAt_apply_basis (I := I) S hS clock ht (x : M) basisM
        (identityInvMetric
          (Idx := Fin (Module.finrank Real (TangentSpace I (x : M))))) hinvM a b]
    simp only [hbasisO]
    simp only [SolutionOn.family_metric]
    dsimp only [SO, DifferentialGeometry.CheegerGromovCompactness.solutionOnRestrictOpen]
    have hvec2 (A B : TangentSpace I x) : vec2 A B = ![A, B] := by
      funext i
      fin_cases i <;> rfl
    have hvec4 (A B C D : TangentSpace I x) :
        vec4 A B C D = ![A, B, C, D] := by
      funext i
      fin_cases i <;> rfl
    have hvec2M (A B : TangentSpace I (x : M)) : vec2 A B = ![A, B] := by
      funext i
      fin_cases i <;> rfl
    have hvec4M (A B C D : TangentSpace I (x : M)) :
        vec4 A B C D = ![A, B, C, D] := by
      funext i
      fin_cases i <;> rfl
    simp_rw [hvec2, hvec4, hvec2M, hvec4M]
    have hnabla2 (A B C D : TangentSpace I (x : M)) :
        metricNabla2Ric (I := I) (M := O)
            ((S.base.metric clock.time).restrictOpen (I := I) O) x
              ![eM.symm A, eM.symm B, eM.symm C, eM.symm D] =
          metricNabla2Ric (I := I) (M := M) (S.base.metric clock.time)
            (x : M) ![A, B, C, D] := by
      simpa only [eM] using metricNabla2Ric_restrictOpen
        (I := I) (S.base.metric clock.time) O x A B C D
    have hRm (A B C D : TangentSpace I (x : M)) :
        metricRm04 (I := I) (M := O)
            ((S.base.metric clock.time).restrictOpen (I := I) O) x
              ![eM.symm A, eM.symm B, eM.symm C, eM.symm D] =
          metricRm04 (I := I) (M := M) (S.base.metric clock.time)
            (x : M) ![A, B, C, D] := by
      simpa only [eM] using metricRm04_restrictOpen
        (I := I) (S.base.metric clock.time) O x A B C D
    have hRic (A B : TangentSpace I (x : M)) :
        metricRicci (I := I) (M := O)
            ((S.base.metric clock.time).restrictOpen (I := I) O) x
              ![eM.symm A, eM.symm B] =
          metricRicci (I := I) (M := M) (S.base.metric clock.time)
            (x : M) ![A, B] := by
      simpa only [eM] using metricRicci_restrictOpen
        (I := I) (S.base.metric clock.time) O x A B
    simp_rw [hnabla2, hRm, hRic]
  have hU (a b : Fin (Module.finrank Real (TangentSpace I (x : M)))) :
      UO ![basisO a, basisO b] = U ![basisM a, basisM b] := by
    change U (eM.toContinuousLinearMap ∘ ![basisO a, basisO b]) =
      U ![basisM a, basisM b]
    apply congrArg U
    funext i
    fin_cases i
    · change eM (basisO a) = basisM a
      rw [hbasisO]
      exact eM.apply_symm_apply (basisM a)
    · change eM (basisO b) = basisM b
      rw [hbasisO]
      exact eM.apply_symm_apply (basisM b)
  have hW (a : Fin (Module.finrank Real (TangentSpace I (x : M)))) :
      WO ![basisO a] = W ![basisM a] := by
    change W (fun i => eM.toContinuousLinearMap (![basisO a] i)) =
      W ![basisM a]
    apply congrArg W
    funext i
    fin_cases i
    change eM (basisO a) = basisM a
    rw [hbasisO]
    exact eM.apply_symm_apply (basisM a)
  rw [hquadraticO, hquadraticM]
  unfold hamiltonBlockQuadratic hamiltonBlockPolarized
  simp_rw [hK, hP, hM, hU, hW]

private theorem hamiltonHarnackQuadraticAt_nonneg_on_slab
    [I.Boundaryless] [NeZero (Module.finrank Real E)]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {alphaMinus origin stop C : Real}
    (hbuffer : alphaMinus < origin)
    (horiginStop : origin < stop)
    (hslab : Set.Icc alphaMinus stop ⊆ D.carrier)
    (hreg : Set.Ioc alphaMinus stop ⊆ D.regular)
    (hcomplete : RiemannianMetricComplete
      (I := I) (S.base.metric alphaMinus))
    (hC : 0 ≤ C)
    (hcurv : ∀ t ∈ Set.Icc alphaMinus stop, ∀ x : M,
      normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) ≤ C)
    (hR : ∀ t ∈ Set.Icc origin stop, ∀ x : M,
      metricAlgebraicCurvatureTensorAt
        (I := I) (M := M) (S.base.metric t) x ∈
          algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    ∀ t, ∀ ht : t ∈ Set.Ioc origin stop, ∀ x : M,
      ∀ U : HamiltonHarnackTwoForm (TangentSpace I x),
      ∀ W : Tensor0SSpace 1 I x,
        0 ≤ hamiltonHarnackQuadraticAt (I := I) S
          ⟨origin, t, ht.1⟩ x U W := by
  intro t ht x U W
  let : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  let O : TopologicalSpace.Opens M :=
    ⟨connectedComponent x, isOpen_connectedComponent⟩
  let : SigmaCompactSpace O := isClosed_connectedComponent.sigmaCompactSpace
  let xO : O := ⟨x, mem_connectedComponent⟩
  let : ConnectedSpace O :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let : IsManifold I 1 O := IsManifold.of_le
    (I := I) (M := O) (n := (∞ : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I 2 O := IsManifold.of_le
    (I := I) (M := O) (n := (∞ : WithTop ℕ∞))
      (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  let : IsManifold I ((∞ : WithTop ℕ∞) + 1) O := by
    change IsManifold I ∞ O
    infer_instance
  let SO := DifferentialGeometry.CheegerGromovCompactness.solutionOnRestrictOpen
    (I := I) S O
  have hSO : IsSolutionOn (I := I) SO :=
    DifferentialGeometry.CheegerGromovCompactness.isSolutionOn_restrictOpen
      (I := I) S hS O
  have hcompleteO : RiemannianMetricComplete
      (I := I) (SO.base.metric alphaMinus) := by
    change RiemannianMetricComplete (I := I)
      ((S.base.metric alphaMinus).restrictOpen (I := I) O)
    exact hcomplete.restrictOpen O isClosed_connectedComponent
  have hcurvO : ∀ s ∈ Set.Icc alphaMinus stop, ∀ y : O,
      normSq0S (I := I) (SO.base.metric s) y 4 (SO.base.rm04 s y) ≤ C := by
    intro s hs y
    change normSq0S (I := I) ((S.base.metric s).restrictOpen (I := I) O)
      y 4 (metricRm04 (I := I) (M := O)
        ((S.base.metric s).restrictOpen (I := I) O) y) ≤ C
    rw [DifferentialGeometry.Tensor0SBundle.normSq0S_restrictOpen_apply]
    have htensor : metricRm04 (I := I) (M := O)
          ((S.base.metric s).restrictOpen (I := I) O) y =
        metricRm04 (I := I) (M := M) (S.base.metric s) (y : M) := by
      ext slots
      have h := DifferentialGeometry.CheegerGromovCompactness.metricRm04_restrictOpen_eval
        (I := I) (S.base.metric s) O y slots
      simp only [mfderiv_subtype_val_apply (I := I) O y] at h
      exact h.trans (congrArg
        (metricRm04 (I := I) (M := M) (S.base.metric s) (y : M))
          (by funext i; rfl))
    rw [htensor]
    exact hcurv s hs (y : M)
  have hRO : ∀ s ∈ Set.Icc origin stop, ∀ y : O,
      metricAlgebraicCurvatureTensorAt
        (I := I) (M := O) (SO.base.metric s) y ∈
          algebraicCurvatureOperatorNonnegativeCone (I := I) (M := O) := by
    intro s hs y
    rw [metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff]
    intro n c v w
    have h :=
      (metricAlgebraicCurvatureTensorAt_mem_curvatureOperatorNonnegativeCone_iff
        (I := I) (M := M) (S.base.metric s) (y : M)).mp
        (hR s hs (y : M)) n c (fun i => v i) (fun i => w i)
    simpa only [SO, DifferentialGeometry.CheegerGromovCompactness.solutionOnRestrictOpen,
      metricRm04StandardAt_restrictOpen,
      mfderiv_subtype_val_apply (I := I) O y] using h
  let clock : HarnackClock := ⟨origin, t, ht.1⟩
  have htreg : t ∈ D.regular :=
    hreg ⟨hbuffer.trans ht.1, ht.2⟩
  let eM := restrictOpenTangentEquiv (I := I) O xO
  let UO : HamiltonHarnackTwoForm (TangentSpace I xO) :=
    U.compContinuousLinearMap eM.toContinuousLinearMap
  let WO : Tensor0SSpace 1 I xO :=
    W.compContinuousLinearMap (fun _ => eM.toContinuousLinearMap)
  have hnonnegative := hamiltonHarnackQuadraticAt_nonneg_on_connected_slab
    (I := I) SO hSO hbuffer horiginStop hslab hreg hcompleteO hC hcurvO hRO
      t ht xO UO WO
  have hrestrict := hamiltonHarnackQuadraticAt_restrictOpen
    (I := I) S hS O clock htreg xO U W
  change hamiltonHarnackQuadraticAt (I := I) SO clock xO UO WO =
    hamiltonHarnackQuadraticAt (I := I) S clock x U W at hrestrict
  rw [hrestrict] at hnonnegative
  exact hnonnegative

theorem hamilton_matrix_harnack
    [I.Boundaryless] [NeZero (Module.finrank Real E)]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (hcomplete : ∀ t ∈ D.regular,
      RiemannianMetricComplete (I := I) (S.base.metric t))
    (hcurv : ∀ a b : Real, Set.Icc a b ⊆ D.regular →
      ∃ C : Real, ∀ t ∈ Set.Icc a b, ∀ x : M,
        normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) ≤ C)
    (hR : ∀ t ∈ D.regular, ∀ x : M,
      metricAlgebraicCurvatureTensorAt
        (I := I) (M := M) (S.base.metric t) x ∈
          algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (clock : HarnackClock)
    (hclock : Set.Icc clock.origin clock.time ⊆ D.regular)
    (x : M) (U : HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x) :
    0 ≤ hamiltonHarnackQuadraticAt (I := I) S clock x U W := by
  have horigin : clock.origin ∈ D.regular :=
    hclock ⟨le_rfl, clock.origin_lt_time.le⟩
  have htime : clock.time ∈ D.regular :=
    hclock ⟨clock.origin_lt_time.le, le_rfl⟩
  obtain ⟨alphaMinus, originUpper, horiginIoo, horiginRegular⟩ :=
    D.exists_Icc_regular horigin
  obtain ⟨timeLower, stop, htimeIoo, htimeRegular⟩ :=
    D.exists_Icc_regular htime
  have hregular : Set.Icc alphaMinus stop ⊆ D.regular := by
    intro s hs
    by_cases hsOrigin : s ≤ clock.origin
    · exact horiginRegular ⟨hs.1, hsOrigin.trans horiginIoo.2.le⟩
    by_cases hsTime : s ≤ clock.time
    · exact hclock ⟨le_of_not_ge hsOrigin, hsTime⟩
    · exact htimeRegular ⟨htimeIoo.1.le.trans (le_of_not_ge hsTime), hs.2⟩
  obtain ⟨C, hCbound⟩ := hcurv alphaMinus stop hregular
  have hC : 0 ≤ C :=
    (normSq0S_nonneg (I := I) (S.base.metric alphaMinus) x 4
      (S.base.rm04 alphaMinus x)).trans
        (hCbound alphaMinus ⟨le_rfl, horiginIoo.1.le.trans
          (clock.origin_lt_time.trans htimeIoo.2).le⟩ x)
  apply hamiltonHarnackQuadraticAt_nonneg_on_slab
      (I := I) S hS horiginIoo.1
      (clock.origin_lt_time.trans htimeIoo.2)
      (fun s hs ↦ D.regular_subset (hregular hs))
      (fun s hs ↦ hregular ⟨hs.1.le, hs.2⟩)
      (hcomplete alphaMinus (hregular ⟨le_rfl,
        horiginIoo.1.le.trans (clock.origin_lt_time.trans htimeIoo.2).le⟩))
      hC hCbound
      (fun s hs ↦ hR s (hregular
        ⟨horiginIoo.1.le.trans hs.1, hs.2⟩))
      clock.time ⟨clock.origin_lt_time, htimeIoo.2.le⟩ x U W

theorem hamilton_ancient_matrix_harnack
    [I.Boundaryless] [NeZero (Module.finrank Real E)]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (hcomplete : ∀ t ∈ D.regular,
      RiemannianMetricComplete (I := I) (S.base.metric t))
    (hcurv : ∀ a b : Real, Set.Icc a b ⊆ D.regular →
      ∃ C : Real, ∀ t ∈ Set.Icc a b, ∀ x : M,
        normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) ≤ C)
    (hR : ∀ t ∈ D.regular, ∀ x : M,
      metricAlgebraicCurvatureTensorAt
        (I := I) (M := M) (S.base.metric t) x ∈
          algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    {t : Real} (hregular : Set.Iic t ⊆ D.regular)
    (x : M) (U : HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x) :
    0 ≤ hamiltonUnshiftedHarnackQuadraticAt (I := I) S t x U W := by
  let q := hamiltonUnshiftedHarnackQuadraticAt (I := I) S t x U W
  let c := inner0S (I := I) (S.base.metric t) x 2
    (metricRicci (I := I) (M := M) (S.base.metric t) x) (W.product W)
  apply hamilton_ancient_matrix_limit_of_all_origins
    (q := q) (c := c) (t := t)
  intro alpha halpha
  let clock : HarnackClock := ⟨alpha, t, halpha⟩
  have hclock : Set.Icc alpha t ⊆ D.regular := by
    intro s hs
    exact hregular hs.2
  have hshift := hamilton_matrix_harnack (I := I) S hS hcomplete hcurv hR
    clock hclock x U W
  rw [hamiltonHarnackQuadraticAt_eq_unshifted_add
    (I := I) S clock x U W] at hshift
  simpa only [q, c, clock, HarnackClock.elapsed] using hshift

theorem hamilton_matrix_harnack_finite_origin
    [I.Boundaryless] [NeZero (Module.finrank Real E)]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (hcomplete : ∀ t ∈ D.regular,
      RiemannianMetricComplete (I := I) (S.base.metric t))
    (hcurv : ∀ a b : Real, Set.Icc a b ⊆ D.regular →
      ∃ C : Real, ∀ t ∈ Set.Icc a b, ∀ x : M,
        normSq0S (I := I) (S.base.metric t) x 4 (S.base.rm04 t x) ≤ C)
    (hR : ∀ t ∈ D.regular, ∀ x : M,
      metricAlgebraicCurvatureTensorAt
        (I := I) (M := M) (S.base.metric t) x ∈
          algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    {t : Real} (ht : 0 < t) (hregular : Set.Ioc 0 t ⊆ D.regular)
    (x : M) (U : HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x) :
    0 ≤ hamiltonHarnackQuadraticAt (I := I) S ⟨0, t, ht⟩ x U W := by
  let q := hamiltonUnshiftedHarnackQuadraticAt (I := I) S t x U W
  let c := inner0S (I := I) (S.base.metric t) x 2
    (metricRicci (I := I) (M := M) (S.base.metric t) x) (W.product W)
  have hlimit : 0 ≤ q + c / (2 * t) :=
    hamilton_finite_origin_matrix_limit ht (fun alpha halpha => by
      let clock : HarnackClock := ⟨alpha, t, halpha.2⟩
      have hclock : Set.Icc alpha t ⊆ D.regular := by
        intro s hs
        exact hregular ⟨halpha.1.trans_le hs.1, hs.2⟩
      have hshift := hamilton_matrix_harnack (I := I) S hS hcomplete hcurv hR
        clock hclock x U W
      rw [hamiltonHarnackQuadraticAt_eq_unshifted_add
        (I := I) S clock x U W] at hshift
      simpa only [q, c, clock, HarnackClock.elapsed] using hshift)
  rw [hamiltonHarnackQuadraticAt_eq_unshifted_add
    (I := I) S ⟨0, t, ht⟩ x U W]
  simpa only [q, c, HarnackClock.elapsed, sub_zero] using hlimit

omit [SigmaCompactSpace M] in
theorem hamilton_matrix_harnack_of_compact
    [I.Boundaryless] [NeZero (Module.finrank Real E)] [CompactSpace M]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (hR : ∀ t ∈ D.regular, ∀ x : M,
      metricAlgebraicCurvatureTensorAt
        (I := I) (M := M) (S.base.metric t) x ∈
          algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    {t : Real} (ht : 0 < t) (hregular : Set.Ioc 0 t ⊆ D.regular)
    (x : M) (U : HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x) :
    0 ≤ hamiltonHarnackQuadraticAt (I := I) S ⟨0, t, ht⟩ x U W := by
  apply hamilton_matrix_harnack_finite_origin (I := I) S hS
    (fun s _ ↦ RiemannianMetricComplete.of_compact (I := I) (S.base.metric s))
    ?_ hR ht hregular x U W
  intro a b hab
  let P := {s : Real // s ∈ Set.Icc a b} × M
  let : CompactSpace {s : Real // s ∈ Set.Icc a b} :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  let : CompactSpace P := inferInstance
  have hRm : Continuous
      (fun q : P => Bundle.TotalSpace.mk' (Tensor0SModel 4 Real E) q.2
        (S.base.rm04 q.1.1 q.2)) :=
    hS.rm04Cont.mono (fun s hs ↦ D.regular_subset (hab hs))
  have hnorm : Continuous
      (fun q : P => normSq0S (I := I) (S.base.metric q.1.1)
        q.2 4 (S.base.rm04 q.1.1 q.2)) := by
    simpa only [SolutionOn.family_metric] using
      metricFamilyNormSq_sections_continuous
        (I := I) (G := S.family) hS.smoothMetric hab
        (fun q : P => q.1) continuous_fst
        (fun q : P => q.2) continuous_snd
        (fun q : P => S.base.rm04 q.1.1 q.2) hRm
  obtain ⟨C, hC⟩ := (isCompact_range hnorm).bddAbove
  exact ⟨C, fun s hs y ↦ hC ⟨(⟨s, hs⟩, y), rfl⟩⟩

omit [SigmaCompactSpace M] in
theorem hamilton_matrix_harnack_of_compact_of_initial_nonnegative
    [I.Boundaryless] [CompactSpace M]
    {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D}
    (hS : IsSmoothSolutionOn (I := I) (M := M) S)
    {T : Real}
    (hdim : ∀ y : M, Module.finrank Real (TangentSpace I y) = 3)
    (hTsub : Set.Icc 0 T ⊆ D.carrier)
    (hTreg : Set.Ioc 0 T ⊆ D.regular)
    (hinit : ∀ y : M,
      metricAlgebraicCurvatureTensorAt
        (I := I) (M := M) (S.base.metric 0) y ∈
          algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    {t : Real} (ht : t ∈ Set.Ioo 0 T)
    (x : M) (U : HamiltonHarnackTwoForm (TangentSpace I x))
    (W : Tensor0SSpace 1 I x) :
    0 ≤ hamiltonHarnackQuadraticAt (I := I) S ⟨0, t, ht.1⟩ x U W := by
  let : NeZero (Module.finrank Real E) := ⟨by
    have hx : Module.finrank Real E = 3 := hdim x
    omega⟩
  have hpreserved := metric_curvature_operator_nonnegative_preserved
    (I := I) hS hdim (le_of_lt (ht.1.trans ht.2)) hTsub hTreg hinit
  let D' := RealTimeInterval.openInterval 0 T t ht
  let S' := S.timeRestrict D'
  have hS' : IsSolutionOn (I := I) S' := by
    apply isSolutionOn_timeRestrict (I := I) hS.isSolution
    · intro s hs
      change s ∈ Set.Ioo 0 T at hs
      exact hTsub ⟨hs.1.le, hs.2.le⟩
    · intro s hs
      change s ∈ Set.Ioo 0 T at hs
      exact hTreg ⟨hs.1, hs.2.le⟩
  have hR' : ∀ s ∈ D'.regular, ∀ y : M,
      metricAlgebraicCurvatureTensorAt
        (I := I) (M := M) (S'.base.metric s) y ∈
          algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) := by
    intro s hs y
    change s ∈ Set.Ioo 0 T at hs
    change metricAlgebraicCurvatureTensorAt
      (I := I) (M := M) (S.base.metric s) y ∈
        algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)
    exact hpreserved s ⟨hs.1.le, hs.2.le⟩ y
  have hregular' : Set.Ioc 0 t ⊆ D'.regular := by
    intro s hs
    change s ∈ Set.Ioo 0 T
    exact ⟨hs.1, hs.2.trans_lt ht.2⟩
  exact hamilton_matrix_harnack_of_compact
    (I := I) S' hS' hR' ht.1 hregular' x U W

omit [SigmaCompactSpace M] in
theorem exists_hamiltonHarnackQuadratic_minimizer
    [I.Boundaryless] [NeZero (Module.finrank Real E)]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (origin : Real) {T : Set Real}
    (hT : IsCompact T) (hTD : T ⊆ D.regular)
    (horigin : ∀ t ∈ T, origin < t)
    (gRef : SmoothRiemannianMetric I M)
    {K : Set M} (hK : IsCompact K)
    (hne : Set.Nonempty
      {q : {t : Real // t ∈ T} ×
          HarnackCarrierTotal (E := E) (I := I) (M := M) |
        q.2.proj ∈ K ∧
          harnackCarrierNormSq (E := E) (I := I) (M := M) gRef q.2 = 1}) :
    ∃ q ∈
        {q : {t : Real // t ∈ T} ×
            HarnackCarrierTotal (E := E) (I := I) (M := M) |
          q.2.proj ∈ K ∧
            harnackCarrierNormSq (E := E) (I := I) (M := M) gRef q.2 = 1},
      IsMinOn
        (fun p : {t : Real // t ∈ T} ×
            HarnackCarrierTotal (E := E) (I := I) (M := M) =>
          hamiltonHarnackQuadraticAt (I := I) S
            ⟨origin, p.1.1, horigin p.1.1 p.1.2⟩
            p.2.proj p.2.2.1 p.2.2.2)
        {p : {t : Real // t ∈ T} ×
            HarnackCarrierTotal (E := E) (I := I) (M := M) |
          p.2.proj ∈ K ∧
            harnackCarrierNormSq (E := E) (I := I) (M := M) gRef p.2 = 1}
        q := by
  have hcompact := harnackCarrierNormSq_time_level_isCompact
    (E := E) (I := I) (M := M) gRef hT hK
  exact hcompact.exists_isMinOn hne
    (hamiltonHarnackQuadratic_continuous
      (I := I) S hS origin hTD horigin).continuousOn

end DifferentialGeometry.PDE.RicciFlow
