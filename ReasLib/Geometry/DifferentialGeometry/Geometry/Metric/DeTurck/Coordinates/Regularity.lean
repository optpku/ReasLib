/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.Formula
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.Continuity
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.JointSmoothness

/-!
# Regularity of the DeTurck terms

Both metrics may vary. Continuous spatial two-jets suffice for the Lie
derivative, while jointly smooth entries give joint smoothness of every term.
-/

noncomputable section

open Bundle Set
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.PDE.DeTurck.DeTurckLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients

namespace DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace ChartGramJetContinuousOn

variable {P : Type*} [TopologicalSpace P] {S : Set P}
  {g b : P → SmoothRiemannianMetric I M} {α : M} {y : P → E}

lemma const (b : SmoothRiemannianMetric I M)
    (hy : ContinuousOn y S) (hm : ∀ p ∈ S, y p ∈ interior (extChartAt I α).target) :
    ChartGramJetContinuousOn (I := I) (fun _ => b) α y S := by
  have h (i j) := chartGramOnE_contDiffOn b α i j
  have hd (l i j) := partialDeriv.contDiffOn_interior (h i j) l
  exact ⟨hm, fun i j => (h i j).continuousOn.comp hy (fun p hp => interior_subset (hm p hp)),
    fun l i j => (hd l i j).continuousOn.comp hy hm,
    fun m l i j => (partialDeriv.contDiffOn (hd l i j) isOpen_interior m).continuousOn.comp hy hm⟩

variable (h : ChartGramJetContinuousOn (I := I) g α y S)
  (hb : ChartGramJetContinuousOn (I := I) b α y S)
include h hb

lemma deTurck (k : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun p => chartDeTurckVFComp (g p) (b p) α k (y p)) S := by
  simp_rw [chartDeTurckVFComp_def]
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    (h.inv i j).mul ((h.christoffel i j k).sub (hb.christoffel i j k))

lemma partialDeTurck (m k : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun p => partialDeriv m (chartDeTurckVFComp (g p) (b p) α k) (y p)) S := by
  refine ContinuousOn.congr ?_ fun p hp =>
    partialDeriv_chartDeTurckVFComp_eq (g p) (b p) α m k (h.mem p hp)
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    ((h.partialInv m i j).mul ((h.christoffel i j k).sub (hb.christoffel i j k))).add
      ((h.inv i j).mul ((h.partialChristoffel m i j k).sub (hb.partialChristoffel m i j k)))

lemma fderivDeTurck (k : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun p => fderiv ℝ (chartDeTurckVFComp (g p) (b p) α k) (y p)) S :=
  partialDeriv.continuousOn_fderiv fun m => h.partialDeTurck hb m k

lemma lieDeTurck (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun p => chartLieDeTurckComp (g p) (b p) α i j (y p)) S := by
  simp_rw [chartLieDeTurckComp_def]
  exact ((continuousOn_finsetSum _ fun k _ => (h.deTurck hb k).mul (h.first k i j)).add
    (continuousOn_finsetSum _ fun k _ => (h.entry k j).mul (h.partialDeTurck hb i k))).add
    (continuousOn_finsetSum _ fun k _ => (h.entry i k).mul (h.partialDeTurck hb j k))

end ChartGramJetContinuousOn

section Smooth

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {S : Set P}
  {g b : P → SmoothRiemannianMetric I M} {α : M} {p : P × E}

namespace ChartGramSmoothWithinAt

lemma const (b : SmoothRiemannianMetric I M)
    (hp : p ∈ S ×ˢ interior (extChartAt I α).target) :
    ChartGramSmoothWithinAt (I := I) (fun _ => b) α S p := by
  refine ⟨hp, fun i j => ?_⟩
  exact (((chartGramOnE_contDiffOn b α i j).mono interior_subset).comp
    contDiffOn_snd (fun _ hq => hq.2)) p hp

variable (h : ChartGramSmoothWithinAt (I := I) g α S p)
  (hb : ChartGramSmoothWithinAt (I := I) b α S p)
include h hb

lemma deTurck (k : Fin (Module.finrank ℝ E)) :
    ContDiffWithinAt ℝ ∞ (fun q : P × E => chartDeTurckVFComp (g q.1) (b q.1) α k q.2)
      (S ×ˢ interior (extChartAt I α).target) p := by
  simp_rw [chartDeTurckVFComp_def]
  exact ContDiffWithinAt.sum fun i _ => ContDiffWithinAt.sum fun j _ =>
    (h.inv i j).mul ((h.christoffel i j k).sub (hb.christoffel i j k))

lemma lieDeTurck (i j : Fin (Module.finrank ℝ E)) :
    ContDiffWithinAt ℝ ∞ (fun q : P × E => chartLieDeTurckComp (g q.1) (b q.1) α i j q.2)
      (S ×ˢ interior (extChartAt I α).target) p := by
  simp_rw [chartLieDeTurckComp_def]
  exact ((ContDiffWithinAt.sum fun k _ =>
    (h.deTurck hb k).mul (h.spatialPartial (h.entry i j) k)).add
      (ContDiffWithinAt.sum fun k _ => (h.entry k j).mul (h.spatialPartial (h.deTurck hb k) i))).add
      (ContDiffWithinAt.sum fun k _ => (h.entry i k).mul (h.spatialPartial (h.deTurck hb k) j))

end ChartGramSmoothWithinAt

end Smooth

end DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.DeTurck

open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [T2Space M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {S : Set P}

/-- Recover the smooth section from its smooth coordinate components. -/
theorem deTurckVF_contMDiffOn_of_components
    (g b : P → SmoothRiemannianMetric I M)
    (h : ∀ α k, ContDiffOn ℝ ∞
      (fun q : P × E => chartDeTurckVFComp (g q.1) (b q.1) α k q.2)
      (S ×ˢ interior (extChartAt I α).target)) :
    ContMDiffOn (𝓘(ℝ, P).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : P × M => (TotalSpace.mk' E q.2 (deTurckVF (g q.1) (b q.1) q.2)
        : TangentBundle I M)) (S ×ˢ univ) := by
  refine contMDiffOn_of_locally_contMDiffOn ?_
  intro p _
  let α := p.2
  refine ⟨univ ×ˢ chartLeviCivitaGoodSet (I := I) α,
    isOpen_univ.prod (chartLeviCivitaGoodSet_isOpen (I := I) α),
    ⟨mem_univ _, self_mem_chartLeviCivitaGoodSet α⟩, ?_⟩
  let U := (S ×ˢ (univ : Set M)) ∩ (univ ×ˢ chartLeviCivitaGoodSet (I := I) α)
  have hU : U ⊆ S ×ˢ chartLeviCivitaGoodSet (I := I) α := fun _ hq => ⟨hq.1.1, hq.2.2⟩
  have hm : MapsTo (fun q : P × M =>
      (TotalSpace.mk' E q.2 (deTurckVF (g q.1) (b q.1) q.2) : TangentBundle I M)) U
      (trivializationAt E (TangentSpace I) α).source := by
    rw [TangentBundle.trivializationAt_source]
    exact fun q hq => chartLeviCivitaGoodSet_mem_chartAt_source (I := I) (hU hq).2
  rw [(trivializationAt E (TangentSpace I) α).contMDiffOn_iff
    (IM := 𝓘(ℝ, P).prod I) (n := ∞) hm]
  refine ⟨contMDiffOn_snd, ContMDiffOn.congr ?_ fun q hq =>
    deTurckVF_trivSnd_eq_chartModelBasis_sum (g q.1) (b q.1) α (hU hq).2⟩
  exact contMDiffOn_finsetSum fun k _ =>
    (contMDiffOn_comp_prod_extChartAt (h α k) hU).smul contMDiffOn_const

/-- A fixed background and jointly smooth metric entries suffice on any time domain. -/
theorem deTurckVF_contMDiffOn_of_chartGram
    (g : P → SmoothRiemannianMetric I M) (b : SmoothRiemannianMetric I M)
    (hg : ∀ α i j, ContDiffOn ℝ ∞ (fun q : P × E => chartGramOnE (g q.1) α i j q.2)
      (S ×ˢ interior (extChartAt I α).target)) :
    ContMDiffOn (𝓘(ℝ, P).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : P × M => (TotalSpace.mk' E q.2 (deTurckVF (g q.1) b q.2)
        : TangentBundle I M)) (S ×ˢ univ) := by
  refine deTurckVF_contMDiffOn_of_components g (fun _ => b) ?_
  intro α k p hp
  have h := ChartGramSmoothWithinAt.of_contDiffOn (g := g) (α := α) (p := p) (hg α) hp
  exact h.deTurck (ChartGramSmoothWithinAt.const b hp) k

end DifferentialGeometry.PDE.DeTurck
