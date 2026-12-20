/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.TimeSobolev.Quadratic.Basic
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Scalar.JointRegularity
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Action.Chart.Defs
import ReasLib.Geometry.DifferentialGeometry.Geometry.Operator.Family.Gram.Smoothness

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman

open Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor.Coordinates (chartCoordCLM)
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Operator

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
variable {D : RealTimeInterval}

private noncomputable def lGramDir
    (S : SolutionOn (I := I) (M := M) D) (p : M)
    (i : Fin (Module.finrank Real E)) (q : Real × E) : E →L[Real] E :=
  (1 / 2 : Real) •
    (fderiv Real (chartGramOp (I := I) S.family p) q) (0, DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i)

private noncomputable def lScalarDir
    (S : SolutionOn (I := I) (M := M) D) (p : M)
    (i : Fin (Module.finrank Real E)) (q : Real × E) : Real :=
  let x := (extChartAt I p).symm q.2
  mvfderiv (I := I) (S.scalar q.1) x
    (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) p i x)

noncomputable def lChartPositionDerivative
    (S : SolutionOn (I := I) (M := M) D) (T a : Real) (p : M)
    {L : Real} (u : timeH1 E L) (r : Real) : E →L[Real] Real :=
  ∑ i : Fin (Module.finrank Real E),
    (inner Real
        (lGramDir (I := I) S p i
          (T - (a + r) ^ 2, u.toFun r) (u.deriv r))
        (u.deriv r) +
      2 * (a + r) ^ 2 *
        lScalarDir (I := I) S p i
          (T - (a + r) ^ 2, u.toFun r)) •
      chartCoordCLM E i

noncomputable def lChartForce
    (S : SolutionOn (I := I) (M := M) D) (T a : Real) (p : M)
    {L : Real} (u : timeH1 E L) (r : Real) : E :=
  (lChartPositionDerivative (I := I) S T a p u r).adjoint 1

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
theorem inner_lChartForce
    (S : SolutionOn (I := I) (M := M) D) (T a : Real) (p : M)
    {L : Real} (u : timeH1 E L) (r : Real) (v : E) :
    inner Real (lChartForce (I := I) S T a p u r) v =
      lChartPositionDerivative (I := I) S T a p u r v := by
  rw [lChartForce, ContinuousLinearMap.adjoint_inner_left]
  rw [real_inner_eq_re_inner, RCLike.inner_apply]
  simp

omit [NeZero (Module.finrank Real E)] [I.Boundaryless] [SigmaCompactSpace M] in
/-- On the regular time interval both spatial derivatives required by the
first variation formula are continuous, including at the ends of the path. -/
theorem continuousOn_lChart_spatial_derivatives
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn (I := I) S) (p : M) :
    ContinuousOn (fun z : Real × E => fderiv Real
      (fun y : E => chartGramOp (I := I) S.family p (z.1, y)) z.2)
      (D.regular ×ˢ interior (extChartAt I p).target) ∧
    ContinuousOn (fun z : Real × E => fderiv Real
      (scalarOnE (I := I) p (S.scalar z.1)) z.2)
      (D.regular ×ˢ interior (extChartAt I p).target) := by
  constructor
  case right =>
    apply (chartScalCov_smooth (I := I) S hS p).continuousOn.congr
    intro z hz
    exact (chartScalCov_eq S hS p hz.1 hz.2).symm
  have hGram := chartGramOp_smooth (I := I) hS.smoothMetric p
    (K := interior (extChartAt I p).target) Subset.rfl
  have hpost : Continuous
      (fun A : (Real × E) →L[Real] (E →L[Real] E) ↦
        A.comp (ContinuousLinearMap.inr Real Real E)) := by
    fun_prop
  apply (hpost.comp_continuousOn (hGram.continuousOn_fderiv_of_isOpen
    (D.regular_isOpen.prod isOpen_interior) (by simp))).congr
  intro z hz
  exact chartGramOp_spatial_fderiv_eq S.family hS.smoothMetric p hz.1 hz.2

private noncomputable def lSpatialGramDir
    (S : SolutionOn (I := I) (M := M) D) (p : M)
    (i : Fin (Module.finrank Real E)) (q : Real × E) : E →L[Real] E :=
  (1 / 2 : Real) •
    (fderiv Real (fun y : E => chartGramOp (I := I) S.family p (q.1, y)) q.2)
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i)

private noncomputable def lSpatialScalarDir
    (S : SolutionOn (I := I) (M := M) D) (p : M)
    (i : Fin (Module.finrank Real E)) (q : Real × E) : Real :=
  fderiv Real (scalarOnE (I := I) p (S.scalar q.1)) q.2
    (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i)

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [SigmaCompactSpace M] in
theorem integrableOn_lChartForce_of_spatial_derivatives
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T a : Real) (p : M)
    {L : Real} (hL : 0 < L) (u : timeH1 E L)
    {J : Set Real}
    (htime : ∀ r ∈ Icc (0 : Real) L, T - (a + r) ^ 2 ∈ J)
    (hreg : ∀ r ∈ Ioo (0 : Real) L, T - (a + r) ^ 2 ∈ D.regular)
    (hGramFd : ContinuousOn (fun z : Real × E => fderiv Real
      (fun y : E => chartGramOp (I := I) S.family p (z.1, y)) z.2)
      (J ×ˢ interior (extChartAt I p).target))
    (hScalFd : ContinuousOn (fun z : Real × E => fderiv Real
      (scalarOnE (I := I) p (S.scalar z.1)) z.2)
      (J ×ˢ interior (extChartAt I p).target))
    (hchart : MapsTo u.toFun (Icc (0 : Real) L)
      (interior (extChartAt I p).target)) :
    IntegrableOn (lChartForce (I := I) S T a p u)
      (Icc (0 : Real) L) volume := by
  classical
  let tau : Real → Real := fun r ↦ T - (a + r) ^ 2
  let Jt : Set Real := tau '' Icc (0 : Real) L
  let K : Set E := u.toFun '' Icc (0 : Real) L
  let U : Set (Real × E) := J ×ˢ interior (extChartAt I p).target
  have htau : ContinuousOn tau (Icc (0 : Real) L) :=
    continuousOn_const.sub ((continuousOn_const.add continuousOn_id).pow 2)
  have hJc : IsCompact Jt := isCompact_Icc.image_of_continuousOn htau
  have hKc : IsCompact K :=
    isCompact_Icc.image_of_continuousOn u.continuousOn_toFun
  have hJreg : Jt ⊆ J := by
    rintro t ⟨r, hr, rfl⟩
    exact htime r hr
  have hKchart : K ⊆ interior (extChartAt I p).target := by
    rintro x ⟨r, hr, rfl⟩
    exact hchart hr
  have hpair : ContinuousOn (fun r ↦ (tau r, u.toFun r))
      (Icc (0 : Real) L) := htau.prodMk u.continuousOn_toFun
  have hpair_mem : MapsTo (fun r ↦ (tau r, u.toFun r))
      (Icc (0 : Real) L) U := by
    intro r hr
    exact ⟨htime r hr, hchart hr⟩
  have hkin (i : Fin (Module.finrank Real E)) : IntegrableOn
      (fun r ↦ inner Real
        (lSpatialGramDir (I := I) S p i (tau r, u.toFun r) (u.deriv r))
        (u.deriv r)) (Icc (0 : Real) L) volume := by
    let A : Real → E →L[Real] E := fun r ↦
      lSpatialGramDir (I := I) S p i (tau r, u.toFun r)
    have hdir : ContinuousOn
        (fun q ↦ lSpatialGramDir (I := I) S p i q) U := by
      exact (hGramFd.clm_apply continuousOn_const).const_smul (1 / 2 : Real)
    have hAcont : ContinuousOn A (Icc (0 : Real) L) :=
      hdir.comp hpair hpair_mem
    have hA : AEStronglyMeasurable A (timeMeasure L) := by
      simpa only [timeMeasure] using
        hAcont.aestronglyMeasurable measurableSet_Icc
    have hdirJK : ContinuousOn
        (fun q ↦ lSpatialGramDir (I := I) S p i q) (Jt ×ˢ K) :=
      hdir.mono (prod_mono hJreg hKchart)
    obtain ⟨C0, hC0⟩ := (hJc.prod hKc).bddAbove_image hdirJK.norm
    let C : NNReal := ⟨max C0 0, le_max_right C0 0⟩
    have hC : ∀ᵐ r ∂timeMeasure L, ‖A r‖ ≤ (C : Real) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      have hmem : (tau r, u.toFun r) ∈ Jt ×ˢ K :=
        ⟨⟨r, hr, rfl⟩, ⟨r, hr, rfl⟩⟩
      exact (hC0 ⟨(tau r, u.toFun r), hmem, rfl⟩).trans
        (le_max_left C0 0)
    have hq := timeQuad_int A hA C hC hL.le u.deriv
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hL.le] at hq
    simpa only [A] using hq
  have hscalar (i : Fin (Module.finrank Real E)) : IntegrableOn
      (fun r ↦ 2 * (a + r) ^ 2 *
        lSpatialScalarDir (I := I) S p i (tau r, u.toFun r))
      (Icc (0 : Real) L) volume := by
    have hsmooth : ContinuousOn
        (fun q : Real × E ↦ lSpatialScalarDir (I := I) S p i q) U :=
      hScalFd.clm_apply continuousOn_const
    have hcomp : ContinuousOn
        (fun r ↦ lSpatialScalarDir (I := I) S p i (tau r, u.toFun r))
        (Icc (0 : Real) L) :=
      hsmooth.comp hpair hpair_mem
    exact (((continuousOn_const.mul
      ((continuousOn_const.add continuousOn_id).pow 2)).mul hcomp)).integrableOn_Icc
  have hcov : IntegrableOn
    (fun r ↦ ∑ i : Fin (Module.finrank Real E),
      (inner Real
          (lSpatialGramDir (I := I) S p i (tau r, u.toFun r) (u.deriv r))
          (u.deriv r) +
        2 * (a + r) ^ 2 *
          lSpatialScalarDir (I := I) S p i (tau r, u.toFun r)) •
        chartCoordCLM E i)
    (Icc (0 : Real) L) volume := by
    change Integrable (fun r ↦ ∑ i : Fin (Module.finrank Real E),
      (inner Real
          (lSpatialGramDir (I := I) S p i (tau r, u.toFun r) (u.deriv r))
          (u.deriv r) +
        2 * (a + r) ^ 2 *
          lSpatialScalarDir (I := I) S p i (tau r, u.toFun r)) •
        chartCoordCLM E i) (volume.restrict (Icc (0 : Real) L))
    refine integrable_finsetSum Finset.univ
      (f := fun i r ↦
        (inner Real
            (lSpatialGramDir (I := I) S p i (tau r, u.toFun r) (u.deriv r))
            (u.deriv r) +
          2 * (a + r) ^ 2 *
            lSpatialScalarDir (I := I) S p i (tau r, u.toFun r)) •
          chartCoordCLM E i) ?_
    intro i _
    exact (hkin i).add (hscalar i) |>.smul_const (chartCoordCLM E i)
  have hadj : Continuous
      (fun A : E →L[Real] Real ↦ A.adjoint (1 : Real)) :=
    (ContinuousLinearMap.adjoint (E := E) (F := Real)).continuous.clm_apply
      continuous_const
  have haeReg : ∀ᵐ r ∂volume.restrict (Icc (0 : Real) L), r ∈ Ioo (0 : Real) L := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hcov' : IntegrableOn
      (lChartPositionDerivative (I := I) S T a p u) (Icc (0 : Real) L) volume := by
    refine hcov.congr ?_
    filter_upwards [haeReg] with r hr
    have hx := hchart ⟨hr.1.le, hr.2.le⟩
    have hG := chartGramOp_spatial_fderiv_eq S.family hS.smoothMetric p (hreg r hr) hx
    have hscalar (i : Fin (Module.finrank Real E)) :
        lSpatialScalarDir (I := I) S p i (tau r, u.toFun r) =
          mvfderiv (I := I) (S.scalar (tau r)) ((extChartAt I p).symm (u.toFun r))
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) p i
              ((extChartAt I p).symm (u.toFun r))) := by
      rw [lSpatialScalarDir, DifferentialGeometry.mvfderiv_real_eq_mfderiv]
      have hsrc : (extChartAt I p).symm (u.toFun r) ∈ (chartAt H p).source := by
        simpa only [extChartAt_source] using (extChartAt I p).map_target (interior_subset hx)
      have hright := (extChartAt I p).right_inv (interior_subset hx)
      have hf := scalarSmoothOfSolution (I := I) S (tau r)
      rw [mfderiv_chartBasisVecFiber_of_mdifferentiableAt
        (I := I) p (hf.mdifferentiableAt (by simp)) hsrc
          (by simpa only [hright] using hx) i]
      simp only [DifferentialGeometry.Tensor.Coordinates.partialDeriv, hright]
      rfl
    unfold lChartPositionDerivative
    apply Finset.sum_congr rfl
    intro i _
    rw [hscalar i]
    dsimp only [lSpatialGramDir]
    rw [hG]
    rfl
  change Integrable (lChartForce (I := I) S T a p u)
    (volume.restrict (Icc (0 : Real) L))
  refine Integrable.mono' hcov'.norm
    (hadj.comp_aestronglyMeasurable hcov'.aestronglyMeasurable) ?_
  filter_upwards [] with r
  change ‖(lChartPositionDerivative (I := I) S T a p u r).adjoint (1 : Real)‖ ≤
    ‖lChartPositionDerivative (I := I) S T a p u r‖
  simpa using
    (lChartPositionDerivative (I := I) S T a p u r).adjoint.le_opNorm (1 : Real)

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [SigmaCompactSpace M] in
theorem integrableOn_lChartForce
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T a : Real) (p : M)
    {L : Real} (hL : 0 < L) (u : timeH1 E L)
    (hreg : ∀ r ∈ Icc (0 : Real) L, T - (a + r) ^ 2 ∈ D.regular)
    (hchart : MapsTo u.toFun (Icc (0 : Real) L)
      (interior (extChartAt I p).target)) :
    IntegrableOn (lChartForce (I := I) S T a p u)
      (Icc (0 : Real) L) volume := by
  obtain ⟨hG, hSc⟩ := continuousOn_lChart_spatial_derivatives S hS p
  exact integrableOn_lChartForce_of_spatial_derivatives S hS T a p hL u hreg
    (fun r hr => hreg r ⟨hr.1.le, hr.2.le⟩) hG hSc hchart

end DifferentialGeometry.PDE.RicciFlow.Perelman

end
