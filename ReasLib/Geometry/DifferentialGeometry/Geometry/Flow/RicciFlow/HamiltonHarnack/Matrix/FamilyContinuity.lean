/-
Integration reference: https://github.com/qinz1yang/differential-geometry
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.CurvatureBlock
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.LeviCivita.Chart.Local
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.MetricFamilySmoothOn
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.ChartBridge.Metric.InverseGram
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.HamiltonHarnack.ActualEvolution
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Ricci.Regularity.Joint

/-! # Joint continuity of the Harnack coefficients -/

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

theorem HamiltonHarnack.tensor0SFamily_chartBasis_eval_continuousOn
    {s : Nat} {K : Set Real}
    {A : (t : Real) → (x : M) → Tensor0SSpace s I x}
    (hA : tensor0SFamilyContinuousOnSet (I := I) (M := M) s K A)
    (alpha : M) (idx : Fin s → Fin (Module.finrank Real E)) :
    ContinuousOn
      (fun q : {t : Real // t ∈ K} × M =>
        A q.1.1 q.2
          (fun k => chartBasisVecFiber (I := I) alpha (idx k) q.2))
      {q : {t : Real // t ∈ K} × M |
        q.2 ∈ (trivializationAt E (TangentSpace I) alpha).baseSet} := by
  rw [continuousOn_iff_continuous_domRestrict]
  let P := {q : {t : Real // t ∈ K} × M //
    q.2 ∈ (trivializationAt E (TangentSpace I) alpha).baseSet}
  have hslot : ∀ k : Fin s, Continuous
      (fun p : P =>
        Bundle.TotalSpace.mk' E p.1.2
          (chartBasisVecFiber (I := I) alpha (idx k) p.1.2)) := by
    intro k
    exact (chartBasisVec_contMDiffOn (I := I) alpha (idx k)).continuousOn.comp_continuous
      (continuous_snd.comp continuous_subtype_val) (fun p => p.2)
  exact hA.eval_continuous
    (P := P) (τ := fun p => p.1.1.1) (b := fun p => p.1.2)
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
    (fun p => p.1.1.2)
    (continuous_snd.comp continuous_subtype_val) hslot

theorem HamiltonHarnack.chartInvGramMatrix_family_continuousOn
    {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {K : Set Real} (hK : K ⊆ D.regular) (alpha : M)
    (i j : Fin (Module.finrank Real E)) :
    ContinuousOn
      (fun q : {t : Real // t ∈ K} × M =>
        chartInvGramMatrix (I := I) (G.metric q.1.1) alpha q.2 i j)
      {q : {t : Real // t ∈ K} × M |
        q.2 ∈ chartLeviCivitaGoodSet (I := I) alpha} := by
  have hincl : ContinuousOn
      (fun q : {t : Real // t ∈ K} × M =>
        ((q.1 : Real), extChartAt I alpha q.2))
      {q : {t : Real // t ∈ K} × M |
        q.2 ∈ chartLeviCivitaGoodSet (I := I) alpha} :=
    (continuous_subtype_val.comp continuous_fst).continuousOn.prodMk
      ((continuousOn_extChartAt (I := I) alpha).comp
        continuous_snd.continuousOn (fun q hq =>
          chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hq))
  have hraw := MetricFamilySmoothOn.chartInvGramOnE_continuousOn
    (I := I) hG hK alpha i j
  refine (hraw.comp hincl (fun q hq =>
    ⟨q.1.2, chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hq⟩)).congr ?_
  intro q hq
  change (chartInvGramMatrix (I := I) (G.metric q.1.1) alpha q.2) i j =
    chartInvGramOnE (I := I) (G.metric q.1.1) alpha i j
      (extChartAt I alpha q.2)
  rw [chartInvGramOnE_def,
    (extChartAt I alpha).left_inv
      (chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hq)]

theorem HamiltonHarnack.chartInvGramMatrix_family_comp_continuous
    {D : RealTimeInterval}
    {G : MetricConnectionFamilyOn (I := I) (M := M) D}
    (hG : MetricFamilySmoothOn (I := I) (M := M) D G.metric)
    {K : Set Real} (hK : K ⊆ D.regular) (alpha : M)
    {P : Type*} [TopologicalSpace P]
    (pull : P → {t : Real // t ∈ K} × M) (hpull : Continuous pull)
    (hgood : ∀ q, (pull q).2 ∈ chartLeviCivitaGoodSet (I := I) alpha)
    (i j : Fin (Module.finrank Real E)) :
    Continuous
      (fun q : P =>
        chartInvGramMatrix (I := I) (G.metric (pull q).1.1)
          alpha (pull q).2 i j) :=
  (chartInvGramMatrix_family_continuousOn
    (I := I) hG hK alpha i j).comp_continuous hpull hgood

variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

omit [SigmaCompactSpace M] in
theorem HamiltonHarnack.hamiltonPAt_family_continuous [I.Boundaryless]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {K : Set Real} (hK : K ⊆ D.regular) :
    tensor0SFamilyContinuousOnSet (I := I) (M := M) 3 K
      (fun t x => hamiltonPAt (I := I) (S.family.metric t) x) := by
  have hnabla := (nablaRicci_cont (I := I) S hS).mono hK
  apply tensor0SFamilyContinuousOnSet_of_chartBasisComp
    (N := fun alpha => (trivializationAt E (TangentSpace I) alpha).baseSet)
    (hN := fun alpha => (trivializationAt E (TangentSpace I) alpha).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) alpha))
  intro alpha idx
  have hmain := tensor0SFamily_chartBasis_eval_continuousOn
    (I := I) hnabla alpha idx
  have hswap := tensor0SFamily_chartBasis_eval_continuousOn
    (I := I) hnabla alpha (fun k => idx ((Equiv.swap (0 : Fin 3) 1) k))
  refine (hmain.sub hswap).congr ?_
  intro q _
  simp only [hamiltonPAt, hamiltonP, Tensor0SSpace.sub_apply,
    Tensor0SSpace.domDomCongr_apply]
  simp [metricNablaRic, SolutionFamily.connection, SolutionFamily.ricci,
    SolutionOn.ricci, SolutionOn.family, metricCov, metricRicci]

omit [SigmaCompactSpace M] in
theorem HamiltonHarnack.hamiltonMAt_origin_family_continuous [I.Boundaryless]
    {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    (origin : Real) {K : Set Real}
    (hK : K ⊆ D.regular) (horigin : ∀ t ∈ K, origin < t) :
    tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 K
      (fun t x =>
        hamiltonMbarAt (I := I) (S.family.metric t) x +
          (1 / (2 * (t - origin)) : Real) •
            metricRicci (I := I) (M := M) (S.family.metric t) x) := by
  classical
  have hnabla2 := (nabla2Ricci_cont (I := I) S hS).mono hK
  have hKcarrier : K ⊆ D.carrier := fun _ ht => D.regular_subset (hK ht)
  have hric := hS.ricciCont.mono hKcarrier
  have hrm := hS.rm04Cont.mono hKcarrier
  apply tensor0SFamilyContinuousOnSet_of_chartBasisComp
    (N := fun alpha => chartLeviCivitaGoodSet (I := I) alpha)
    (hN := fun alpha => (chartLeviCivitaGoodSet_isOpen (I := I) alpha).mem_nhds
      (self_mem_chartLeviCivitaGoodSet (I := I) (α := alpha)))
  intro alpha idx
  let U : Set ({t : Real // t ∈ K} × M) :=
    {q | q.2 ∈ chartLeviCivitaGoodSet (I := I) alpha}
  have hgoodBase : U ⊆
      {q : {t : Real // t ∈ K} × M |
        q.2 ∈ (trivializationAt E (TangentSpace I) alpha).baseSet} := by
    intro q hq
    exact chartLeviCivitaGoodSet_mem_baseSet (I := I) hq
  have hn2 (a b c d : Fin (Module.finrank Real E)) : ContinuousOn
      (fun q : {t : Real // t ∈ K} × M =>
        metricNabla2Ric (I := I) (M := M) (S.family.metric q.1.1) q.2
          ![chartBasisVecFiber (I := I) alpha a q.2,
            chartBasisVecFiber (I := I) alpha b q.2,
            chartBasisVecFiber (I := I) alpha c q.2,
            chartBasisVecFiber (I := I) alpha d q.2]) U := by
    refine ((tensor0SFamily_chartBasis_eval_continuousOn
      (I := I) hnabla2 alpha ![a, b, c, d]).mono hgoodBase).congr ?_
    intro q _
    change
      metricNabla2Ric (I := I) (M := M) (S.family.metric q.1.1) q.2
          ![chartBasisVecFiber (I := I) alpha a q.2,
            chartBasisVecFiber (I := I) alpha b q.2,
            chartBasisVecFiber (I := I) alpha c q.2,
            chartBasisVecFiber (I := I) alpha d q.2] =
        metricNabla2Ric (I := I) (M := M) (S.family.metric q.1.1) q.2
          (fun k => chartBasisVecFiber (I := I) alpha (![a, b, c, d] k) q.2)
    apply congrArg
    funext k
    fin_cases k <;> rfl
  have hricComp (a b : Fin (Module.finrank Real E)) : ContinuousOn
      (fun q : {t : Real // t ∈ K} × M =>
        metricRicci (I := I) (M := M) (S.family.metric q.1.1) q.2
          ![chartBasisVecFiber (I := I) alpha a q.2,
            chartBasisVecFiber (I := I) alpha b q.2]) U := by
    refine ((tensor0SFamily_chartBasis_eval_continuousOn
      (I := I) hric alpha ![a, b]).mono hgoodBase).congr ?_
    intro q _
    simp only [SolutionOn.ricci, SolutionFamily.ricci]
    change
      metricRicci (I := I) (M := M) (S.family.metric q.1.1) q.2
          ![chartBasisVecFiber (I := I) alpha a q.2,
            chartBasisVecFiber (I := I) alpha b q.2] =
        metricRicci (I := I) (M := M) (S.family.metric q.1.1) q.2
          (fun k => chartBasisVecFiber (I := I) alpha (![a, b] k) q.2)
    apply congrArg
    funext k
    fin_cases k <;> rfl
  have hrmComp (a b c d : Fin (Module.finrank Real E)) : ContinuousOn
      (fun q : {t : Real // t ∈ K} × M =>
        metricRm04 (I := I) (M := M) (S.family.metric q.1.1) q.2
          ![chartBasisVecFiber (I := I) alpha a q.2,
            chartBasisVecFiber (I := I) alpha b q.2,
            chartBasisVecFiber (I := I) alpha c q.2,
            chartBasisVecFiber (I := I) alpha d q.2]) U := by
    refine ((tensor0SFamily_chartBasis_eval_continuousOn
      (I := I) hrm alpha ![a, b, c, d]).mono hgoodBase).congr ?_
    intro q _
    simp only [SolutionOn.family, SolutionFamily.rm04]
    change
      metricRm04 (I := I) (M := M) (S.family.metric q.1.1) q.2
          ![chartBasisVecFiber (I := I) alpha a q.2,
            chartBasisVecFiber (I := I) alpha b q.2,
            chartBasisVecFiber (I := I) alpha c q.2,
            chartBasisVecFiber (I := I) alpha d q.2] =
        metricRm04 (I := I) (M := M) (S.family.metric q.1.1) q.2
          (fun k => chartBasisVecFiber (I := I) alpha (![a, b, c, d] k) q.2)
    apply congrArg
    funext k
    fin_cases k <;> rfl
  have hinv (i j : Fin (Module.finrank Real E)) : ContinuousOn
      (fun q : {t : Real // t ∈ K} × M =>
        (chartInvGramMatrix (I := I) (S.family.metric q.1.1) alpha q.2) i j) U := by
    simpa only [U] using chartInvGramMatrix_family_continuousOn
      (I := I) (G := S.family) hS.smoothMetric hK alpha i j
  have htime : Continuous
      (fun q : {t : Real // t ∈ K} × M => (q.1 : Real)) :=
    continuous_subtype_val.comp continuous_fst
  have helapsed : Continuous
      (fun q : {t : Real // t ∈ K} × M => (q.1 : Real) - origin) :=
    htime.sub continuous_const
  have hden : Continuous
      (fun q : {t : Real // t ∈ K} × M => 2 * ((q.1 : Real) - origin)) :=
    continuous_const.mul helapsed
  have hden_ne : ∀ q : {t : Real // t ∈ K} × M,
      2 * ((q.1 : Real) - origin) ≠ 0 := by
    intro q
    exact mul_ne_zero (by norm_num)
      (ne_of_gt (sub_pos.mpr (horigin q.1.1 q.1.2)))
  have hshift : Continuous
      (fun q : {t : Real // t ∈ K} × M =>
        1 / (2 * ((q.1 : Real) - origin))) :=
    continuous_const.div hden hden_ne
  have hfirst : ContinuousOn
      (fun q : {t : Real // t ∈ K} × M =>
        ∑ i, ∑ j,
          (chartInvGramMatrix (I := I) (S.family.metric q.1.1)
              alpha q.2) i j *
            metricNabla2Ric (I := I) (M := M) (S.family.metric q.1.1) q.2
              ![chartBasisVecFiber (I := I) alpha i q.2,
                chartBasisVecFiber (I := I) alpha j q.2,
                chartBasisVecFiber (I := I) alpha (idx 0) q.2,
                chartBasisVecFiber (I := I) alpha (idx 1) q.2]) U := by
    exact continuousOn_finsetSum Finset.univ fun i _ =>
      continuousOn_finsetSum Finset.univ fun j _ =>
      (hinv i j).mul (hn2 i j (idx 0) (idx 1))
  have hsecond : ContinuousOn
      (fun q : {t : Real // t ∈ K} × M =>
        ∑ i, ∑ j,
          (chartInvGramMatrix (I := I) (S.family.metric q.1.1)
              alpha q.2) i j *
            metricNabla2Ric (I := I) (M := M) (S.family.metric q.1.1) q.2
              ![chartBasisVecFiber (I := I) alpha i q.2,
                chartBasisVecFiber (I := I) alpha (idx 0) q.2,
                chartBasisVecFiber (I := I) alpha (idx 1) q.2,
                chartBasisVecFiber (I := I) alpha j q.2]) U := by
    exact continuousOn_finsetSum Finset.univ fun i _ =>
      continuousOn_finsetSum Finset.univ fun j _ =>
      (hinv i j).mul (hn2 i (idx 0) (idx 1) j)
  have hcurv : ContinuousOn
      (fun q : {t : Real // t ∈ K} × M =>
        ∑ i, ∑ j,
          (chartInvGramMatrix (I := I) (S.family.metric q.1.1)
              alpha q.2) i j *
            (∑ k, ∑ l,
              (chartInvGramMatrix (I := I) (S.family.metric q.1.1)
                  alpha q.2) k l *
                (metricRm04 (I := I) (M := M) (S.family.metric q.1.1) q.2
                    ![chartBasisVecFiber (I := I) alpha (idx 0) q.2,
                      chartBasisVecFiber (I := I) alpha k q.2,
                      chartBasisVecFiber (I := I) alpha i q.2,
                      chartBasisVecFiber (I := I) alpha (idx 1) q.2] *
                  metricRicci (I := I) (M := M) (S.family.metric q.1.1) q.2
                    ![chartBasisVecFiber (I := I) alpha l q.2,
                      chartBasisVecFiber (I := I) alpha j q.2]))) U := by
    exact continuousOn_finsetSum Finset.univ fun i _ =>
      continuousOn_finsetSum Finset.univ fun j _ =>
        (hinv i j).mul (continuousOn_finsetSum Finset.univ fun k _ =>
          continuousOn_finsetSum Finset.univ fun l _ =>
            (hinv k l).mul
              ((hrmComp (idx 0) k i (idx 1)).mul (hricComp l j)))
  have hformulaCont := ((hfirst.sub hsecond).add hcurv).add
    (hshift.continuousOn.mul (hricComp (idx 0) (idx 1)))
  refine hformulaCont.congr ?_
  intro q hq
  have hxbase : q.2 ∈ (trivializationAt E (TangentSpace I) alpha).baseSet :=
    chartLeviCivitaGoodSet_mem_baseSet (I := I) hq
  let basis := chartBasisFamily (I := I) alpha hxbase
  let clock : HarnackClock := ⟨origin, q.1.1, horigin q.1.1 q.1.2⟩
  have hinverse : MetricInverseInBasis (I := I)
      (S.family.metric q.1.1) q.2 basis
      (fun i j => (chartInvGramMatrix (I := I)
        (S.family.metric q.1.1) alpha q.2) i j) := by
    simpa only [basis] using chartInvGram_inverse
      (I := I) (S.family.metric q.1.1) alpha hxbase
  have hformula := hamiltonMAt_apply_basis
    (I := I) S hS clock (hK q.1.2) q.2 basis
      (fun i j => (chartInvGramMatrix (I := I)
      (S.family.metric q.1.1) alpha q.2) i j)
      hinverse (idx 0) (idx 1)
  have hvec2 (A B : TangentSpace I q.2) : vec2 A B = ![A, B] := by
    funext k
    fin_cases k <;> rfl
  have hvec4 (A B C D : TangentSpace I q.2) :
      vec4 A B C D = ![A, B, C, D] := by
    funext k
    fin_cases k <;> rfl
  simp_rw [hvec2, hvec4] at hformula
  have hslots :
      (fun k : Fin 2 => chartBasisVecFiber (I := I) alpha (idx k) q.2) =
        ![basis (idx 0), basis (idx 1)] := by
    funext k
    fin_cases k <;> simp [basis, chartBasisFamily_apply]
  have hM :
      hamiltonMbarAt (I := I) (S.family.metric q.1.1) q.2 +
          (1 / (2 * (q.1.1 - origin)) : Real) •
            metricRicci (I := I) (M := M) (S.family.metric q.1.1) q.2 =
        hamiltonMAt (I := I) clock (S.family.metric q.1.1) q.2 := by
    simp [hamiltonMAt, clock, HarnackClock.elapsed]
  change
    (hamiltonMbarAt (I := I) (S.family.metric q.1.1) q.2 +
        (1 / (2 * (q.1.1 - origin)) : Real) •
          metricRicci (I := I) (M := M) (S.family.metric q.1.1) q.2)
      (fun k => chartBasisVecFiber (I := I) alpha (idx k) q.2) = _
  rw [hM, hslots]
  simpa [clock, HarnackClock.elapsed, basis, chartBasisFamily_apply]
    using hformula

end DifferentialGeometry.PDE.RicciFlow
