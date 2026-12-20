/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.JointSmoothness
import ReasLib.Geometry.DifferentialGeometry.Analysis.Calculus.TimeJet.Commutation
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import ReasLib.Geometry.DifferentialGeometry.Geometry.Operator.Family.Basic
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
import ReasLib.Geometry.DifferentialGeometry.Geometry.Operator.Gradient.Basic

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open Bundle Set
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology BigOperators

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M]

omit [CompleteSpace E] in
@[deprecated_arg hJ _hJ (since := "2026-12-15"),
  deprecated_arg hk _hk (since := "2026-12-15")]
theorem chartGram_jet_continuousOn_of_contMDiffOn
    (g : Real → SmoothRiemannianMetric I M) {J : Set Real}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (Set.univ : Set M))) (_hJ : UniqueDiffOn Real J)
    (α : M) {S : Set (Real × M)}
    (hS : S ⊆ J ×ˢ chartLeviCivitaGoodSet (I := I) α)
    (k : Nat) (_hk : k ≤ 2) (i j : Fin (Module.finrank Real E)) :
    ContinuousOn
      (fun q : Real × M =>
        iteratedFDeriv Real k
          (chartGramOnE (I := I) (g q.1) α i j)
          (extChartAt I α q.2)) S := by
  have hF := chartGramOnE_contDiffOn_of_contMDiffOn (I := I) g hg α i j
  exact (contMDiffOn_iteratedFDeriv_comp_prod_extChartAt hF hS k).continuousOn

omit [CompleteSpace E] in
@[deprecated_arg hJ _hJ (since := "2026-12-15")]
theorem chartGramPartialOnE_contDiffOn_of_contMDiffOn
    (g : Real → SmoothRiemannianMetric I M) {J : Set Real}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (Set.univ : Set M))) (_hJ : UniqueDiffOn Real J)
    (α : M) (m i j : Fin (Module.finrank Real E)) :
    ContDiffOn Real ∞
      (fun p : Real × E =>
        partialDeriv (E := E) m (chartGramOnE (I := I) (g p.1) α i j) p.2)
      (J ×ˢ interior (extChartAt I α).target) := by
  have hF := chartGramOnE_contDiffOn_of_contMDiffOn (I := I) g hg α i j
  exact partialDeriv.contDiffOn_prod hF isOpen_interior m

omit [CompleteSpace E] in
theorem chartInvGramOnE_contDiffOn_of_contMDiffOn
    (g : Real → SmoothRiemannianMetric I M) {J : Set Real}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (Set.univ : Set M))) (α : M)
    (a b : Fin (Module.finrank Real E)) :
    ContDiffOn Real ∞
      (fun p : Real × E => chartInvGramOnE (I := I) (g p.1) α a b p.2)
      (J ×ˢ interior (extChartAt I α).target) := by
  intro p hp
  have h := ChartGramSmoothWithinAt.of_contDiffOn (I := I) (g := g) (α := α) (p := p)
    (chartGramOnE_contDiffOn_of_contMDiffOn (I := I) g hg α) hp
  exact h.inv a b

omit [CompleteSpace E] in
theorem chartInvGramOnE_continuousOn_of_contMDiffOn
    (g : Real → SmoothRiemannianMetric I M) {J : Set Real}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (Set.univ : Set M))) (α : M)
    (a b : Fin (Module.finrank Real E)) :
    ContinuousOn
      (fun p : Real × E => chartInvGramOnE (I := I) (g p.1) α a b p.2)
      (J ×ˢ interior (extChartAt I α).target) :=
  (chartInvGramOnE_contDiffOn_of_contMDiffOn (I := I) g hg α a b).continuousOn

omit [CompleteSpace E] in
@[deprecated_arg hJ _hJ (since := "2026-12-15")]
theorem chartChristoffelOnE_contDiffOn_of_contMDiffOn
    (g : Real → SmoothRiemannianMetric I M) {J : Set Real}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (Set.univ : Set M))) (_hJ : UniqueDiffOn Real J)
    (α : M) (i j k : Fin (Module.finrank Real E)) :
    ContDiffOn Real ∞
      (fun p : Real × E => chartChristoffel (I := I) (g p.1) α i j k p.2)
      (J ×ˢ interior (extChartAt I α).target) := by
  intro p hp
  have h := ChartGramSmoothWithinAt.of_contDiffOn (I := I) (g := g) (α := α) (p := p)
    (chartGramOnE_contDiffOn_of_contMDiffOn (I := I) g hg α) hp
  exact h.christoffel i j k

omit [CompleteSpace E] in
theorem chartChristoffelOnE_continuousOn_of_contMDiffOn
    (g : Real → SmoothRiemannianMetric I M) {J : Set Real}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (Set.univ : Set M))) (hJ : UniqueDiffOn Real J)
    (α : M) (i j k : Fin (Module.finrank Real E)) :
    ContinuousOn
      (fun p : Real × E => chartChristoffel (I := I) (g p.1) α i j k p.2)
      (J ×ˢ interior (extChartAt I α).target) :=
  (chartChristoffelOnE_contDiffOn_of_contMDiffOn (I := I) g hg hJ α i j k).continuousOn

omit [CompleteSpace E] in
private theorem scalarPartialOnE_continuousOn
    (α : M) {ρ : M → Real} (hρ : ContMDiff I 𝓘(Real, Real) ∞ ρ)
    (J : Set Real) (i : Fin (Module.finrank Real E)) :
    ContinuousOn
      (fun p : Real × E =>
        partialDeriv (E := E) i (scalarOnE (I := I) α ρ) p.2)
      (J ×ˢ interior (extChartAt I α).target) := by
  have hpartial := partialDeriv.contDiffOn_interior (scalarOnE_contDiffOn (I := I) α hρ) i
  exact hpartial.continuousOn.comp continuousOn_snd fun _ hp => hp.2

omit [CompleteSpace E] in
private theorem scalarSecondPartialOnE_continuousOn
    (α : M) {ρ : M → Real} (hρ : ContMDiff I 𝓘(Real, Real) ∞ ρ)
    (J : Set Real) (i j : Fin (Module.finrank Real E)) :
    ContinuousOn
      (fun p : Real × E =>
        partialDeriv (E := E) i
          (partialDeriv (E := E) j (scalarOnE (I := I) α ρ)) p.2)
      (J ×ˢ interior (extChartAt I α).target) := by
  have hfirst := partialDeriv.contDiffOn_interior (scalarOnE_contDiffOn (I := I) α hρ) j
  have hsecond := partialDeriv.contDiffOn hfirst isOpen_interior i
  exact hsecond.continuousOn.comp continuousOn_snd fun _ hp => hp.2

omit [CompleteSpace E] in
private theorem gradientCoeffOnE_continuousOn
    (g : Real → SmoothRiemannianMetric I M) {J : Set Real}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (Set.univ : Set M)))
    (α : M) {ρ : M → Real}
    (hρ : ContMDiff I (modelWithCornersSelf Real Real) ∞ ρ)
    (i : Fin (Module.finrank Real E)) :
    ContinuousOn
      (fun p : Real × E =>
        ∑ j : Fin (Module.finrank Real E),
          chartInvGramOnE (I := I) (g p.1) α i j p.2 *
            partialDeriv (E := E) j (scalarOnE (I := I) α ρ) p.2)
      (J ×ˢ interior (extChartAt I α).target) := by
  classical
  refine continuousOn_finsetSum _ fun j _ => ?_
  exact (chartInvGramOnE_continuousOn_of_contMDiffOn (I := I) g hg α i j).mul
    (scalarPartialOnE_continuousOn (I := I) α hρ J j)

omit [CompleteSpace E] in
theorem gradient_continuousOn_of_contMDiffOn [I.Boundaryless]
    (g : Real → SmoothRiemannianMetric I M) {J : Set Real}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (Set.univ : Set M)))
    {ρ : M → Real}
    (hρ : ContMDiff I (modelWithCornersSelf Real Real) ∞ ρ) :
    ContinuousOn
      (fun p : Real × M =>
        (TotalSpace.mk' E p.2
          (gradFun (I := I) (g p.1) ρ p.2) : TangentBundle I M))
      (J ×ˢ (Set.univ : Set M)) := by
  classical
  refine continuousOn_of_locally_continuousOn ?_
  intro p hp
  let α := p.2
  let e := trivializationAt E (TangentSpace I : M → Type _) α
  let U : Set (Real × M) := Set.univ ×ˢ e.baseSet
  have hpU : p ∈ U := ⟨Set.mem_univ _, by simp [e, α]⟩
  refine ⟨U, isOpen_univ.prod e.open_baseSet, hpU, ?_⟩
  let S : Set (Real × M) := J ×ˢ e.baseSet
  let ψ : Real × M → Real × E := fun q => (q.1, extChartAt I α q.2)
  have hψ : ContinuousOn ψ S :=
    continuous_fst.continuousOn.prodMk
      ((continuousOn_extChartAt (I := I) α).comp continuous_snd.continuousOn
        fun q hq => by
          rw [extChartAt_source_eq_chartAt_source (I := I)]
          simpa [e] using hq.2)
  have hmapsψ : MapsTo ψ S
      (J ×ˢ interior (extChartAt I α).target) := by
    intro q hq
    refine ⟨hq.1, ?_⟩
    apply extChartAt_target_subset_interior_of_boundaryless (I := I) α
    apply (extChartAt I α).map_source
    rw [extChartAt_source_eq_chartAt_source (I := I)]
    simpa [e] using hq.2
  let coeff : Fin (Module.finrank Real E) → Real × M → Real := fun i q =>
    ∑ j : Fin (Module.finrank Real E),
      chartInvGramOnE (I := I) (g q.1) α i j (extChartAt I α q.2) *
        partialDeriv (E := E) j (scalarOnE (I := I) α ρ) (extChartAt I α q.2)
  have hcoeff : ∀ i, ContinuousOn (coeff i) S := by
    intro i
    have h := (gradientCoeffOnE_continuousOn (I := I) g hg α hρ i).comp hψ hmapsψ
    refine h.congr ?_
    intro q hq
    rfl
  let coord : Real × M → E := fun q =>
    ∑ i : Fin (Module.finrank Real E), coeff i q • chartModelBasis E i
  have hcoord : ContinuousOn coord S := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    exact (hcoeff i).smul continuousOn_const
  let toPair : Real × M → M × E := fun q => (q.2, coord q)
  have hpair : ContinuousOn toPair S :=
    continuous_snd.continuousOn.prodMk hcoord
  have hmapsPair : MapsTo toPair S (e.baseSet ×ˢ (Set.univ : Set E)) := by
    intro q hq
    exact ⟨hq.2, Set.mem_univ _⟩
  have htotal := e.continuousOn_symm.comp hpair hmapsPair
  refine (htotal.congr ?_).mono ?_
  · intro q hq
    have hbase : q.2 ∈ e.baseSet := hq.2
    have hsource : q.2 ∈ (extChartAt I α).source := by
      rw [extChartAt_source_eq_chartAt_source (I := I)]
      simpa [e] using hbase
    have hcoord_eq : coord q =
        ∑ i : Fin (Module.finrank Real E),
          gradChartCoeff (I := I) (g q.1) α ρ i q.2 • chartModelBasis E i := by
      simp only [coord, coeff, gradChartCoeff_def, chartInvGramOnE_def]
      rw [(extChartAt I α).left_inv hsource]
    change (TotalSpace.mk' E q.2
      (gradFun (I := I) (g q.1) ρ q.2) : TangentBundle I M) =
        TotalSpace.mk' E q.2 (e.symm q.2 (coord q))
    congr 1
    rw [← e.symmL_apply (R := Real) hbase (coord q)]
    rw [hcoord_eq, map_sum]
    simp only [map_smul]
    rw [← gradChartLocal_eq_gradFun (I := I) (g q.1) α
      (hρ.mdifferentiable (by simp) q.2) hbase
      (extChartAt_target_subset_interior_of_boundaryless (I := I) α
        ((extChartAt I α).map_source hsource))]
    symm
    unfold gradChartLocal
    apply Finset.sum_congr rfl
    intro i _
    rw [chartBasisVecFiber, Trivialization.symmL_apply _ hbase]
  · intro q hq
    exact ⟨hq.1.1, hq.2.2⟩

omit [CompleteSpace E] in
private theorem gradientNormSqOnE_continuousOn
    (g : Real → SmoothRiemannianMetric I M) {J : Set Real}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (Set.univ : Set M)))
    (α : M) {ρ : M → Real} (hρ : ContMDiff I 𝓘(Real, Real) ∞ ρ) :
    ContinuousOn
      (fun p : Real × E =>
        ∑ i : Fin (Module.finrank Real E), ∑ j : Fin (Module.finrank Real E),
          chartInvGramOnE (I := I) (g p.1) α i j p.2 *
            partialDeriv (E := E) j (scalarOnE (I := I) α ρ) p.2 *
            partialDeriv (E := E) i (scalarOnE (I := I) α ρ) p.2)
      (J ×ˢ interior (extChartAt I α).target) := by
  classical
  refine continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => ?_
  exact ((chartInvGramOnE_continuousOn_of_contMDiffOn (I := I) g hg α i j).mul
    (scalarPartialOnE_continuousOn (I := I) α hρ J j)).mul
    (scalarPartialOnE_continuousOn (I := I) α hρ J i)

omit [CompleteSpace E] in
private theorem leviCivitaLaplacianOnE_continuousOn
    (g : Real → SmoothRiemannianMetric I M) {J : Set Real}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (Set.univ : Set M))) (hJ : UniqueDiffOn Real J)
    (α : M) {ρ : M → Real} (hρ : ContMDiff I 𝓘(Real, Real) ∞ ρ) :
    ContinuousOn
      (fun p : Real × E =>
        ∑ i : Fin (Module.finrank Real E), ∑ j : Fin (Module.finrank Real E),
          chartInvGramOnE (I := I) (g p.1) α i j p.2 *
            (partialDeriv (E := E) i
                (partialDeriv (E := E) j (scalarOnE (I := I) α ρ)) p.2 -
              ∑ k : Fin (Module.finrank Real E),
                chartChristoffel (I := I) (g p.1) α i j k p.2 *
                  partialDeriv (E := E) k (scalarOnE (I := I) α ρ) p.2))
      (J ×ˢ interior (extChartAt I α).target) := by
  classical
  refine continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => ?_
  refine (chartInvGramOnE_continuousOn_of_contMDiffOn (I := I) g hg α i j).mul ?_
  refine (scalarSecondPartialOnE_continuousOn (I := I) α hρ J i j).sub ?_
  refine continuousOn_finsetSum _ fun k _ => ?_
  exact (chartChristoffelOnE_continuousOn_of_contMDiffOn (I := I) g hg hJ α i j k).mul
    (scalarPartialOnE_continuousOn (I := I) α hρ J k)

omit [CompleteSpace E] in
theorem gradient_norm_sq_continuousOn_of_contMDiffOn [I.Boundaryless]
    (g : Real → SmoothRiemannianMetric I M) {J : Set Real}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (Set.univ : Set M)))
    {ρ : M → Real} (hρ : ContMDiff I 𝓘(Real, Real) ∞ ρ) :
    ContinuousOn
      (fun p : Real × M =>
        (g p.1).inner p.2
          (gradientFun (I := I) (g p.1) ρ p.2)
          (gradientFun (I := I) (g p.1) ρ p.2))
      (J ×ˢ (Set.univ : Set M)) := by
  classical
  refine continuousOn_of_locally_continuousOn ?_
  intro p hp
  let α := p.2
  let U : Set (Real × M) := Set.univ ×ˢ chartLeviCivitaGoodSet (I := I) α
  have hpU : p ∈ U := ⟨Set.mem_univ _, self_mem_chartLeviCivitaGoodSet (I := I) (α := α)⟩
  refine ⟨U, isOpen_univ.prod (chartLeviCivitaGoodSet_isOpen (I := I) α), hpU, ?_⟩
  let S : Set (Real × M) := J ×ˢ chartLeviCivitaGoodSet (I := I) α
  have hψ : ContinuousOn (fun q : Real × M => (q.1, extChartAt I α q.2)) S :=
    continuous_fst.continuousOn.prodMk
      ((continuousOn_extChartAt (I := I) α).comp continuous_snd.continuousOn
        fun q hq => chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hq.2)
  have hmaps : MapsTo (fun q : Real × M => (q.1, extChartAt I α q.2)) S
      (J ×ˢ interior (extChartAt I α).target) :=
    fun q hq => ⟨hq.1,
      chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hq.2⟩
  have hlocal := (gradientNormSqOnE_continuousOn (I := I) g hg α hρ).comp hψ hmaps
  refine (hlocal.congr ?_).mono ?_
  · intro q hq
    simp only [Function.comp_apply]
    change (g q.1).inner q.2
        (gradFun (I := I) (g q.1) ρ q.2)
        (gradFun (I := I) (g q.1) ρ q.2) = _
    rw [grad_norm_sq_chart (I := I) (g q.1) α (hρ.mdifferentiable (by simp) q.2)
      (chartLeviCivitaGoodSet_mem_chartAt_source (I := I) hq.2)]
    simp only [chartInvGramOnE_def]
    rw [(extChartAt I α).left_inv
      (chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hq.2)]
  · intro q hq
    exact ⟨hq.1.1, hq.2.2⟩

omit [CompleteSpace E] in
theorem leviCivitaLaplacian_continuousOn_of_contMDiffOn [I.Boundaryless] [T2Space M]
    (g : Real → SmoothRiemannianMetric I M) {J : Set Real}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (Set.univ : Set M))) (hJ : UniqueDiffOn Real J)
    {ρ : M → Real} (hρ : ContMDiff I 𝓘(Real, Real) ∞ ρ) :
    ContinuousOn
      (fun p : Real × M =>
        laplacian (I := I) (LeviCivita (I := I) (g p.1))
          (g p.1) ρ p.2)
      (J ×ˢ (Set.univ : Set M)) := by
  classical
  refine continuousOn_of_locally_continuousOn ?_
  intro p hp
  let α := p.2
  let U : Set (Real × M) := Set.univ ×ˢ chartLeviCivitaGoodSet (I := I) α
  have hpU : p ∈ U := ⟨Set.mem_univ _, self_mem_chartLeviCivitaGoodSet (I := I) (α := α)⟩
  refine ⟨U, isOpen_univ.prod (chartLeviCivitaGoodSet_isOpen (I := I) α), hpU, ?_⟩
  let S : Set (Real × M) := J ×ˢ chartLeviCivitaGoodSet (I := I) α
  have hψ : ContinuousOn (fun q : Real × M => (q.1, extChartAt I α q.2)) S :=
    continuous_fst.continuousOn.prodMk
      ((continuousOn_extChartAt (I := I) α).comp continuous_snd.continuousOn
        fun q hq => chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hq.2)
  have hmaps : MapsTo (fun q : Real × M => (q.1, extChartAt I α q.2)) S
      (J ×ˢ interior (extChartAt I α).target) :=
    fun q hq => ⟨hq.1,
      chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hq.2⟩
  have hlocal :=
    (leviCivitaLaplacianOnE_continuousOn (I := I) g hg hJ α hρ).comp hψ hmaps
  refine (hlocal.congr ?_).mono ?_
  · intro q hq
    simp only [Function.comp_apply]
    rw [laplacian_eq_chart_hessian_trace (I := I) (g q.1) α hρ
      (chartLeviCivitaGoodSet_mem_chartAt_source (I := I) hq.2)]
    simp only [chartHessianTensor_def, chartIteratedPartialDeriv_def,
      chartInvGramOnE_def]
    rw [(extChartAt I α).left_inv
      (chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hq.2)]
  · intro q hq
    exact ⟨hq.1.1, hq.2.2⟩

namespace MetricConnectionFamily

omit [CompleteSpace E] in
theorem heatOperatorWithDrift_continuousOn_of_contMDiffOn
    [I.Boundaryless] [T2Space M]
    (G : MetricConnectionFamily (I := I) (M := M) ℝ) {J : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (G.metric p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (Set.univ : Set M)))
    (hJ : UniqueDiffOn ℝ J)
    (hconn : ∀ t ∈ J, G.connection t = LeviCivita (I := I) (G.metric t))
    (X : ℝ → (x : M) → TangentSpace I x)
    (hX : ContinuousOn (fun p : ℝ × M =>
      (TotalSpace.mk' E p.2 (X p.1 p.2) : TangentBundle I M))
      (J ×ˢ (Set.univ : Set M)))
    {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ) :
    ContinuousOn (fun p : ℝ × M =>
      heatOperatorWithDrift (I := I) G p.1 (X p.1) ρ p.2)
      (J ×ˢ (Set.univ : Set M)) := by
  have hgrad := gradient_continuousOn_of_contMDiffOn G.metric hg hρ
  have hdrift : ContinuousOn (fun p : ℝ × M =>
      driftTerm (I := I) G p.1 (X p.1) ρ p.2) (J ×ˢ (Set.univ : Set M)) := by
    intro p hp
    have hpair : ContinuousWithinAt
        (fun q : ℝ × M => TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) q.2
          ((G.metric q.1).inner q.2 (X q.1 q.2)
            (gradientAt (I := I) G q.1 ρ q.2)))
        (J ×ˢ (Set.univ : Set M)) p :=
      (hg.continuousOn p hp).clm_bundle_apply₂ (F₁ := E) (F₂ := E) (hX p hp) (hgrad p hp)
    simp only [FiberBundle.continuousWithinAt_totalSpace] at hpair
    exact hpair.2
  have hlap := leviCivitaLaplacian_continuousOn_of_contMDiffOn
    G.metric hg hJ hρ
  refine (hlap.add hdrift).congr ?_
  intro p hp
  simp only [heatOperatorWithDrift, laplacianAt, hconn p.1 hp.1, Pi.add_apply]

end MetricConnectionFamily

end DifferentialGeometry.Geometry.Curvature
