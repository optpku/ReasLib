/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import ReasLib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.ChartFrame.ChartMetric
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.ChartFrame.ChartSection
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

def chartLeviCivitaGoodSet (α : M) : Set M :=
  (extChartAt I α).source ∩
    (trivializationAt E (TangentSpace I) α).baseSet ∩
    (extChartAt I α) ⁻¹' interior ((extChartAt I α).target : Set E)

omit [FiniteDimensional ℝ E] in
lemma chartLeviCivitaGoodSet_isOpen (α : M) :
    IsOpen (chartLeviCivitaGoodSet (I := I) α) := by
  classical
  set S₁ : Set M := (extChartAt I α).source
  set S₂ : Set M := (trivializationAt E (TangentSpace I) α).baseSet
  set S₃ : Set M :=
    (extChartAt I α) ⁻¹' interior ((extChartAt I α).target : Set E)
  have hS₁ : IsOpen S₁ := isOpen_extChartAt_source α
  have hS₂ : IsOpen S₂ := (trivializationAt E (TangentSpace I) α).open_baseSet
  have hcap_open : IsOpen (S₁ ∩ S₃) := by
    have hcont : ContinuousOn (extChartAt I α) S₁ := continuousOn_extChartAt α
    have hopen_int : IsOpen (interior ((extChartAt I α).target : Set E)) :=
      isOpen_interior
    have hpre :
        S₁ ∩ S₃ =
          S₁ ∩ (extChartAt I α) ⁻¹' interior ((extChartAt I α).target : Set E) := rfl
    rw [hpre]
    exact hcont.isOpen_inter_preimage hS₁ hopen_int
  have heq : chartLeviCivitaGoodSet (I := I) α = (S₁ ∩ S₃) ∩ S₂ := by
    ext x
    simp only [chartLeviCivitaGoodSet, S₁, S₂, S₃, Set.mem_inter_iff]
    tauto
  rw [heq]
  exact hcap_open.inter hS₂

omit [FiniteDimensional ℝ E] in
lemma mem_chartLeviCivitaGoodSet_iff {α x : M} :
    x ∈ chartLeviCivitaGoodSet (I := I) α ↔
      x ∈ (extChartAt I α).source ∧
        x ∈ (trivializationAt E (TangentSpace I) α).baseSet ∧
        extChartAt I α x ∈ interior ((extChartAt I α).target : Set E) := by
  unfold chartLeviCivitaGoodSet
  rw [Set.mem_inter_iff, Set.mem_inter_iff, and_assoc]
  rfl

omit [FiniteDimensional ℝ E] in
lemma chartLeviCivitaGoodSet_mem_extChartAt_source {α x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) :
    x ∈ (extChartAt I α).source :=
  ((mem_chartLeviCivitaGoodSet_iff.mp hx)).1

omit [FiniteDimensional ℝ E] in
lemma chartLeviCivitaGoodSet_mem_chartAt_source {α x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) :
    x ∈ (chartAt H α).source := by
  have := chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hx
  simpa using this

omit [FiniteDimensional ℝ E] in
lemma chartLeviCivitaGoodSet_mem_baseSet {α x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) :
    x ∈ (trivializationAt E (TangentSpace I) α).baseSet :=
  ((mem_chartLeviCivitaGoodSet_iff.mp hx)).2.1

omit [FiniteDimensional ℝ E] in
lemma chartLeviCivitaGoodSet_extChartAt_mem_interior {α x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) :
    extChartAt I α x ∈ interior ((extChartAt I α).target : Set E) :=
  ((mem_chartLeviCivitaGoodSet_iff.mp hx)).2.2

omit [FiniteDimensional ℝ E] in
lemma extChartAt_symm_mem_chartLeviCivitaGoodSet {α : M} {y : E}
    (hy : y ∈ interior (extChartAt I α).target) :
    (extChartAt I α).symm y ∈ chartLeviCivitaGoodSet (I := I) α := by
  refine mem_chartLeviCivitaGoodSet_iff.mpr
    ⟨(extChartAt I α).map_target (interior_subset hy),
      Tensor.Coordinates.extChartAt_symm_mem_trivializationAt_baseSet α (interior_subset hy), ?_⟩
  rw [(extChartAt I α).right_inv (interior_subset hy)]
  exact hy

omit [FiniteDimensional ℝ E] in
/-- Transfer continuity from moving points on a manifold to moving coordinates. -/
lemma continuousOn_of_comp_prod_extChartAt
    {P F : Type*} [TopologicalSpace P] [TopologicalSpace F] {J : Set P}
    {α : M} {f : P × E → F}
    (h : ContinuousOn (fun q : P × M => f (q.1, extChartAt I α q.2))
      (J ×ˢ chartLeviCivitaGoodSet (I := I) α)) :
    ContinuousOn f (J ×ˢ interior (extChartAt I α).target) := by
  have hσ : ContinuousOn (fun q : P × E => (q.1, (extChartAt I α).symm q.2))
      (J ×ˢ interior (extChartAt I α).target) :=
    continuousOn_fst.prodMk (((continuousOn_extChartAt_symm (I := I) α).mono
      interior_subset).comp continuousOn_snd fun _ hq => hq.2)
  refine (h.comp hσ fun _ hq =>
    ⟨hq.1, extChartAt_symm_mem_chartLeviCivitaGoodSet hq.2⟩).congr ?_
  intro q hq
  simp only [Function.comp_apply, (extChartAt I α).right_inv (interior_subset hq.2)]

omit [FiniteDimensional ℝ E] in
lemma self_mem_chartLeviCivitaGoodSet [BoundarylessManifold I M] (α : M) :
    α ∈ chartLeviCivitaGoodSet (I := I) α := by
  refine mem_chartLeviCivitaGoodSet_iff.mpr ⟨?_, ?_, ?_⟩
  · exact mem_extChartAt_source α
  · exact FiberBundle.mem_baseSet_trivializationAt' α
  · have hint : I.IsInteriorPoint α := BoundarylessManifold.isInteriorPoint
    exact (ModelWithCorners.isInteriorPoint_iff).mp hint

section Parameters

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {J : Set P} {S : Set (P × M)} {α : M}

omit [FiniteDimensional ℝ E] [NormedAddCommGroup P] [NormedSpace ℝ P] in
lemma mapsTo_prod_extChartAt
    (hS : S ⊆ J ×ˢ chartLeviCivitaGoodSet (I := I) α) :
    MapsTo (fun q : P × M => (q.1, extChartAt I α q.2)) S
      (J ×ˢ interior (extChartAt I α).target) :=
  fun _ hq => ⟨(hS hq).1, chartLeviCivitaGoodSet_extChartAt_mem_interior (hS hq).2⟩

omit [FiniteDimensional ℝ E] in
lemma contMDiffOn_prod_extChartAt
    (hS : S ⊆ J ×ˢ chartLeviCivitaGoodSet (I := I) α) :
    ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, P × E) ∞
      (fun q : P × M => (q.1, extChartAt I α q.2)) S := by
  refine ContMDiffOn.prodMk_space contMDiffOn_fst ?_
  exact (contMDiffOn_extChartAt (I := I) (x := α)).comp contMDiffOn_snd fun _ hq =>
    chartLeviCivitaGoodSet_mem_chartAt_source (I := I) (hS hq).2

omit [FiniteDimensional ℝ E] in
lemma contMDiffOn_comp_prod_extChartAt {f : P × E → F}
    (hf : ContDiffOn ℝ ∞ f (J ×ˢ interior (extChartAt I α).target))
    (hS : S ⊆ J ×ˢ chartLeviCivitaGoodSet (I := I) α) :
    ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, F) ∞
      (fun q : P × M => f (q.1, extChartAt I α q.2)) S :=
  fun q hq => (hf _ (mapsTo_prod_extChartAt hS hq)).comp_contMDiffWithinAt
    (f := fun r : P × M => (r.1, extChartAt I α r.2)) (contMDiffOn_prod_extChartAt hS q hq) (mapsTo_prod_extChartAt hS)

omit [FiniteDimensional ℝ E] in
/-- All spatial derivatives of a smooth family in coordinates are smooth on the
chart, with no regularity or interior hypothesis on the parameter set. -/
lemma contMDiffOn_iteratedFDeriv_comp_prod_extChartAt {f : P × E → F}
    (hf : ContDiffOn ℝ ∞ f (J ×ˢ interior (extChartAt I α).target))
    (hS : S ⊆ J ×ˢ chartLeviCivitaGoodSet (I := I) α) (k : ℕ) :
    ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, E [×k]→L[ℝ] F) ∞
      (fun q : P × M => iteratedFDeriv ℝ k (fun y => f (q.1, y)) (extChartAt I α q.2)) S :=
  contMDiffOn_comp_prod_extChartAt
    (hf.smooth_iteratedFDeriv_prodMk_right isOpen_interior k) hS

omit [FiniteDimensional ℝ E] in
/-- Check joint smoothness locally by passing to coordinates in the second
variable. The parameter set is arbitrary, so the test applies at endpoints. -/
lemma contMDiffOn_of_comp_prod_extChartAt_symm [BoundarylessManifold I M]
    {f : P × M → F}
    (hf : ∀ a : M, ContDiffOn ℝ ∞ (fun p : P × E => f (p.1, (extChartAt I a).symm p.2))
      (J ×ˢ interior (extChartAt I a).target)) :
    ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, F) ∞ f (J ×ˢ univ) := by
  refine contMDiffOn_of_locally_contMDiffOn ?_
  intro p _
  refine ⟨univ ×ˢ chartLeviCivitaGoodSet (I := I) p.2,
    isOpen_univ.prod (chartLeviCivitaGoodSet_isOpen (I := I) p.2),
    ⟨mem_univ _, self_mem_chartLeviCivitaGoodSet _⟩, ?_⟩
  refine (contMDiffOn_comp_prod_extChartAt (hf p.2)
    (S := (J ×ˢ univ) ∩ (univ ×ˢ chartLeviCivitaGoodSet (I := I) p.2))
    (fun _ h => ⟨h.1.1, h.2.2⟩)).congr ?_
  intro q hq
  rw [(extChartAt I p.2).left_inv (chartLeviCivitaGoodSet_mem_extChartAt_source hq.2.2)]

end Parameters

omit [FiniteDimensional ℝ E] in
theorem chartLeviCivitaGoodSet_eq_extChartAt_source
    [I.Boundaryless] (α : M) :
    chartLeviCivitaGoodSet (I := I) α = (extChartAt I α).source := by
  classical
  have hbase :
      (trivializationAt E (TangentSpace I) α).baseSet = (chartAt H α).source :=
    trivializationAt_baseSet_eq_chartAt_source (I := I) α
  have hbase_extSource :
      (trivializationAt E (TangentSpace I) α).baseSet = (extChartAt I α).source := by
    rw [hbase, extChartAt_source_eq_chartAt_source (I := I)]
  have h_target_open : IsOpen ((extChartAt I α).target : Set E) :=
    isOpen_extChartAt_target (I := I) α
  have h_interior_eq :
      interior ((extChartAt I α).target : Set E) = (extChartAt I α).target :=
    h_target_open.interior_eq
  apply Set.eq_of_subset_of_subset
  · intro x hx
    exact chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hx
  · intro x hx
    refine (mem_chartLeviCivitaGoodSet_iff (I := I)).mpr ?_
    refine ⟨hx, ?_, ?_⟩
    · rw [hbase_extSource]
      exact hx
    · have h_map : extChartAt I α x ∈ (extChartAt I α).target :=
        (extChartAt I α).map_source hx
      rw [h_interior_eq]
      exact h_map

omit [FiniteDimensional ℝ E] in
theorem mem_chartLeviCivitaGoodSet_iff_mem_extChartAt_source
    [I.Boundaryless] (α x : M) :
    x ∈ chartLeviCivitaGoodSet (I := I) α ↔ x ∈ (extChartAt I α).source := by
  rw [chartLeviCivitaGoodSet_eq_extChartAt_source (I := I) α]

def christoffelCorrection (g : SmoothRiemannianMetric I M)
    (α : M) (x : M) (Y : E) :
    TangentSpace I x →L[ℝ] E :=
  ∑ i : Fin (Module.finrank ℝ E),
    ∑ j : Fin (Module.finrank ℝ E),
      ∑ k : Fin (Module.finrank ℝ E),
        (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap.comp
            (trivToE (I := I) α x)).smulRight
          (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr Y j *
              chartChristoffel (I := I) g α i j k (extChartAt I α x)) •
            (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k)

lemma christoffelCorrection_apply
    (g : SmoothRiemannianMetric I M) (α : M) (x : M) (Y : E)
    (v : TangentSpace I x) :
    christoffelCorrection (I := I) g α x Y v =
      ∑ i : Fin (Module.finrank ℝ E),
        ∑ j : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (trivToE (I := I) α x v)) i *
                ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr Y) j *
                chartChristoffel (I := I) g α i j k (extChartAt I α x)) •
              (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k := by
  classical
  unfold christoffelCorrection
  rw [sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [sum_apply]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [sum_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [ContinuousLinearMap.smulRight_apply]
  rw [ContinuousLinearMap.comp_apply]
  have hcoord : ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord i).toContinuousLinearMap
      (trivToE (I := I) α x v) =
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (trivToE (I := I) α x v)) i := by
    rfl
  rw [hcoord]
  rw [smul_smul, ← mul_assoc]

lemma christoffelCorrection_add
    (g : SmoothRiemannianMetric I M) (α : M) (x : M) (Y Y' : E)
    (v : TangentSpace I x) :
    christoffelCorrection (I := I) g α x (Y + Y') v =
      christoffelCorrection (I := I) g α x Y v +
        christoffelCorrection (I := I) g α x Y' v := by
  classical
  rw [christoffelCorrection_apply, christoffelCorrection_apply,
      christoffelCorrection_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hrepr : ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (Y + Y')) j =
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr Y) j +
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr Y') j := by
    rw [map_add]; rfl
  rw [hrepr]
  rw [show ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (trivToE (I := I) α x v)) i *
        (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr Y) j + ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr Y') j) *
        chartChristoffel (I := I) g α i j k (extChartAt I α x) =
      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (trivToE (I := I) α x v)) i *
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr Y) j *
          chartChristoffel (I := I) g α i j k (extChartAt I α x) +
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (trivToE (I := I) α x v)) i *
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr Y') j *
          chartChristoffel (I := I) g α i j k (extChartAt I α x) by ring]
  rw [add_smul]

lemma christoffelCorrection_smul
    (g : SmoothRiemannianMetric I M) (α : M) (x : M) (c : ℝ) (Y : E)
    (v : TangentSpace I x) :
    christoffelCorrection (I := I) g α x (c • Y) v =
      c • christoffelCorrection (I := I) g α x Y v := by
  classical
  rw [christoffelCorrection_apply, christoffelCorrection_apply]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  have hrepr : ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (c • Y)) j =
      c * ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr Y) j := by
    rw [map_smul]; rfl
  rw [hrepr]
  rw [show ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (trivToE (I := I) α x v)) i *
        (c * ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr Y) j) *
        chartChristoffel (I := I) g α i j k (extChartAt I α x) =
      c * (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (trivToE (I := I) α x v)) i *
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr Y) j *
          chartChristoffel (I := I) g α i j k (extChartAt I α x)) by ring]
  rw [← smul_smul]

def chartLeviCivitaInnerCLM (g : SmoothRiemannianMetric I M)
    (α : M) (σ : Π x : M, TangentSpace I x) (x : M) :
    TangentSpace I x →L[ℝ] E :=
  (fderiv ℝ (chartESectionRepr (I := I) α σ ∘ (extChartAt I α).symm)
      (extChartAt I α x)).comp (trivToE (I := I) α x) +
  christoffelCorrection (I := I) g α x (chartESectionRepr (I := I) α σ x)

lemma chartLeviCivitaInnerCLM_apply
    (g : SmoothRiemannianMetric I M) (α : M)
    (σ : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    chartLeviCivitaInnerCLM (I := I) g α σ x v =
      fderiv ℝ (chartESectionRepr (I := I) α σ ∘ (extChartAt I α).symm)
          (extChartAt I α x) (trivToE (I := I) α x v) +
        christoffelCorrection (I := I) g α x
          (chartESectionRepr (I := I) α σ x) v := by
  classical
  unfold chartLeviCivitaInnerCLM
  rw [add_apply, ContinuousLinearMap.comp_apply]

open scoped Classical in
def chartLeviCivita (g : SmoothRiemannianMetric I M) (α : M) :
    (Π x : M, TangentSpace I x) →
      (Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x) :=
  fun σ x =>
    if x ∈ chartLeviCivitaGoodSet (I := I) α then
      (trivFromE (I := I) α x).comp
        (chartLeviCivitaInnerCLM (I := I) g α σ x)
    else 0

lemma chartLeviCivita_eq_of_mem (g : SmoothRiemannianMetric I M) (α : M)
    (σ : Π x : M, TangentSpace I x) {x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) :
    chartLeviCivita (I := I) g α σ x =
      (trivFromE (I := I) α x).comp
        (chartLeviCivitaInnerCLM (I := I) g α σ x) := by
  classical
  simp only [chartLeviCivita, ite_eq_left hx]

lemma chartLeviCivita_apply (g : SmoothRiemannianMetric I M)
    (α : M) (σ : Π x : M, TangentSpace I x) {x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) (v : TangentSpace I x) :
    chartLeviCivita (I := I) g α σ x v =
      trivFromE (I := I) α x
        (fderiv ℝ (chartESectionRepr (I := I) α σ ∘ (extChartAt I α).symm)
            (extChartAt I α x) (trivToE (I := I) α x v) +
          christoffelCorrection (I := I) g α x
            (chartESectionRepr (I := I) α σ x) v) := by
  classical
  rw [chartLeviCivita_eq_of_mem (I := I) g α σ hx]
  rw [ContinuousLinearMap.comp_apply]
  rw [chartLeviCivitaInnerCLM_apply]

omit [FiniteDimensional ℝ E] in
lemma differentiableAt_chartE_pullback_of_MDiff
    (α : M) {σ : Π x : M, TangentSpace I x} {x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α)
    (hσ : MDiffAt (T% σ) x) :
    DifferentiableAt ℝ
      (chartESectionRepr (I := I) α σ ∘ (extChartAt I α).symm)
      (extChartAt I α x) :=
  (mdifferentiableAt_section_iff_chartE_fderiv (I := I) α σ
    (chartLeviCivitaGoodSet_mem_chartAt_source (I := I) hx)
    (chartLeviCivitaGoodSet_mem_baseSet (I := I) hx)
    (chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hx)).mp hσ

lemma chartLeviCivita_add (g : SmoothRiemannianMetric I M) (α : M)
    {σ σ' : Π x : M, TangentSpace I x} {x : M}
    (hσ : MDiffAt (T% σ) x) (hσ' : MDiffAt (T% σ') x)
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) :
    chartLeviCivita (I := I) g α (σ + σ') x =
      chartLeviCivita (I := I) g α σ x + chartLeviCivita (I := I) g α σ' x := by
  classical
  apply ContinuousLinearMap.ext
  intro v
  rw [chartLeviCivita_apply (I := I) g α (σ + σ') hx v]
  rw [add_apply,
      chartLeviCivita_apply (I := I) g α σ hx v,
      chartLeviCivita_apply (I := I) g α σ' hx v]
  rw [← map_add]
  congr 1
  have hsum_pull :
      (chartESectionRepr (I := I) α (σ + σ') ∘ (extChartAt I α).symm) =
        (chartESectionRepr (I := I) α σ ∘ (extChartAt I α).symm) +
          (chartESectionRepr (I := I) α σ' ∘ (extChartAt I α).symm) := by
    funext y
    change chartESectionRepr (I := I) α (σ + σ') ((extChartAt I α).symm y) =
      chartESectionRepr (I := I) α σ ((extChartAt I α).symm y) +
        chartESectionRepr (I := I) α σ' ((extChartAt I α).symm y)
    exact chartE_section_repr_add (I := I) α σ σ' ((extChartAt I α).symm y)
  have hdiff_σ : DifferentiableAt ℝ
      (chartESectionRepr (I := I) α σ ∘ (extChartAt I α).symm)
      (extChartAt I α x) :=
    differentiableAt_chartE_pullback_of_MDiff (I := I) α hx hσ
  have hdiff_σ' : DifferentiableAt ℝ
      (chartESectionRepr (I := I) α σ' ∘ (extChartAt I α).symm)
      (extChartAt I α x) :=
    differentiableAt_chartE_pullback_of_MDiff (I := I) α hx hσ'
  have hfderiv_split :
      fderiv ℝ
          (chartESectionRepr (I := I) α (σ + σ') ∘ (extChartAt I α).symm)
          (extChartAt I α x) =
        fderiv ℝ
            (chartESectionRepr (I := I) α σ ∘ (extChartAt I α).symm)
            (extChartAt I α x) +
          fderiv ℝ
              (chartESectionRepr (I := I) α σ' ∘ (extChartAt I α).symm)
              (extChartAt I α x) := by
    rw [hsum_pull]
    exact fderiv_add hdiff_σ hdiff_σ'
  have hsec_add :
      chartESectionRepr (I := I) α (σ + σ') x =
        chartESectionRepr (I := I) α σ x +
          chartESectionRepr (I := I) α σ' x :=
    chartE_section_repr_add (I := I) α σ σ' x
  rw [hfderiv_split]
  rw [hsec_add]
  rw [christoffelCorrection_add (I := I) g α x
        (chartESectionRepr (I := I) α σ x)
        (chartESectionRepr (I := I) α σ' x) v]
  rw [add_apply]
  abel

lemma chartLeviCivita_leibniz (g : SmoothRiemannianMetric I M) (α : M)
    {σ : Π x : M, TangentSpace I x} {f : M → ℝ} {x : M}
    (hσ : MDiffAt (T% σ) x) (hf : MDiffAt f x)
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) :
    chartLeviCivita (I := I) g α (f • σ) x =
      f x • chartLeviCivita (I := I) g α σ x +
        (mvfderiv (I := I) f x).smulRight (σ x) := by
  classical
  apply ContinuousLinearMap.ext
  intro v
  rw [chartLeviCivita_apply (I := I) g α (f • σ) hx v]
  rw [add_apply, smul_apply,
      chartLeviCivita_apply (I := I) g α σ hx v,
      ContinuousLinearMap.smulRight_apply]
  have hsmul_pull :
      (chartESectionRepr (I := I) α (f • σ) ∘ (extChartAt I α).symm) =
        ((f ∘ (extChartAt I α).symm) •
          (chartESectionRepr (I := I) α σ ∘ (extChartAt I α).symm)) := by
    funext y
    have heq :
        chartESectionRepr (I := I) α (f • σ) ((extChartAt I α).symm y) =
          f ((extChartAt I α).symm y) •
            chartESectionRepr (I := I) α σ ((extChartAt I α).symm y) := by
      have hpt :
          chartESectionRepr (I := I) α
              (fun z => f z • σ z)
              ((extChartAt I α).symm y) =
            f ((extChartAt I α).symm y) •
              chartESectionRepr (I := I) α σ ((extChartAt I α).symm y) :=
        chartE_section_repr_smul_function (I := I) α f σ
          ((extChartAt I α).symm y)
      exact hpt
    change chartESectionRepr (I := I) α (f • σ) ((extChartAt I α).symm y) =
      f ((extChartAt I α).symm y) •
        chartESectionRepr (I := I) α σ ((extChartAt I α).symm y)
    exact heq
  have hdiff_σ : DifferentiableAt ℝ
      (chartESectionRepr (I := I) α σ ∘ (extChartAt I α).symm)
      (extChartAt I α x) :=
    differentiableAt_chartE_pullback_of_MDiff (I := I) α hx hσ
  have hdiff_f : DifferentiableAt ℝ (f ∘ (extChartAt I α).symm)
      (extChartAt I α x) := by
    have hxsrc : x ∈ (extChartAt I α).source := by
      have := chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hx
      simpa using this
    have hxφ_inv : (extChartAt I α).symm (extChartAt I α x) = x :=
      (extChartAt I α).left_inv hxsrc
    have hxφ_target : extChartAt I α x ∈ (extChartAt I α).target :=
      (extChartAt I α).map_source hxsrc
    have hsymm_within :
        MDifferentiableWithinAt 𝓘(ℝ, E) I (extChartAt I α).symm
          (range I) (extChartAt I α x) :=
      mdifferentiableWithinAt_extChartAt_symm (I := I) (x := α) hxφ_target
    have hint_open : IsOpen (interior ((extChartAt I α).target : Set E)) :=
      isOpen_interior
    have hxint :
        extChartAt I α x ∈ interior ((extChartAt I α).target : Set E) :=
      chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hx
    have hrange_nhds : range I ∈ 𝓝 (extChartAt I α x) := by
      exact Filter.mem_of_superset
        (Filter.mem_of_superset (hint_open.mem_nhds hxint) interior_subset)
        (extChartAt_target_subset_range α)
    have hf_within :
        MDifferentiableWithinAt 𝓘(ℝ, E) 𝓘(ℝ) (f ∘ (extChartAt I α).symm)
          (range I) (extChartAt I α x) :=
      MDifferentiableAt.comp_mdifferentiableWithinAt_of_eq
        (I' := I) (I'' := 𝓘(ℝ)) (g := f) (f := (extChartAt I α).symm)
        (s := range I) (x := extChartAt I α x) (y := x)
        hf hsymm_within hxφ_inv
    have hf_at : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (f ∘ (extChartAt I α).symm)
        (extChartAt I α x) :=
      hf_within.mdifferentiableAt hrange_nhds
    exact hf_at.differentiableAt
  have hfderiv_split :
      fderiv ℝ
          (chartESectionRepr (I := I) α (f • σ) ∘ (extChartAt I α).symm)
          (extChartAt I α x) =
        (f ∘ (extChartAt I α).symm) (extChartAt I α x) •
            fderiv ℝ
              (chartESectionRepr (I := I) α σ ∘ (extChartAt I α).symm)
              (extChartAt I α x) +
          (fderiv ℝ (f ∘ (extChartAt I α).symm) (extChartAt I α x)).smulRight
            ((chartESectionRepr (I := I) α σ ∘ (extChartAt I α).symm)
                (extChartAt I α x)) := by
    rw [hsmul_pull]
    exact fderiv_smul hdiff_f hdiff_σ
  have hxsrc : x ∈ (extChartAt I α).source := by
    have := chartLeviCivitaGoodSet_mem_extChartAt_source (I := I) hx
    simpa using this
  have hxφ_inv : (extChartAt I α).symm (extChartAt I α x) = x :=
    (extChartAt I α).left_inv hxsrc
  have hfφ : (f ∘ (extChartAt I α).symm) (extChartAt I α x) = f x := by
    change f ((extChartAt I α).symm (extChartAt I α x)) = f x
    rw [hxφ_inv]
  have hσφ : (chartESectionRepr (I := I) α σ ∘ (extChartAt I α).symm)
        (extChartAt I α x) = chartESectionRepr (I := I) α σ x := by
    change chartESectionRepr (I := I) α σ
        ((extChartAt I α).symm (extChartAt I α x)) =
      chartESectionRepr (I := I) α σ x
    rw [hxφ_inv]
  rw [hfφ, hσφ] at hfderiv_split
  have hLfd_apply :
      fderiv ℝ
          (chartESectionRepr (I := I) α (f • σ) ∘ (extChartAt I α).symm)
          (extChartAt I α x) (trivToE (I := I) α x v) =
        f x • fderiv ℝ
            (chartESectionRepr (I := I) α σ ∘ (extChartAt I α).symm)
            (extChartAt I α x) (trivToE (I := I) α x v) +
          fderiv ℝ (f ∘ (extChartAt I α).symm) (extChartAt I α x)
              (trivToE (I := I) α x v) •
            chartESectionRepr (I := I) α σ x := by
    rw [hfderiv_split]
    rw [add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply]
  have hsec_smul :
      chartESectionRepr (I := I) α (f • σ) x =
        f x • chartESectionRepr (I := I) α σ x :=
    chartE_section_repr_smul_function (I := I) α f σ x
  have hChristoffel_lhs :
      christoffelCorrection (I := I) g α x
          (chartESectionRepr (I := I) α (f • σ) x) v =
        f x • christoffelCorrection (I := I) g α x
            (chartESectionRepr (I := I) α σ x) v := by
    rw [hsec_smul, christoffelCorrection_smul]
  have hxsrc_chart : x ∈ (chartAt H α).source :=
    chartLeviCivitaGoodSet_mem_chartAt_source (I := I) hx
  have hxint :
      extChartAt I α x ∈ interior ((extChartAt I α).target : Set E) :=
    chartLeviCivitaGoodSet_extChartAt_mem_interior (I := I) hx
  have hmf_to_fderiv :
      (mfderiv I 𝓘(ℝ) f x) v =
        fderiv ℝ (f ∘ (extChartAt I α).symm) (extChartAt I α x)
          (trivToE (I := I) α x v) :=
    mfderiv_scalar_eq_chart_fderiv (I := I) α f hxsrc_chart hxint hf v
  have hextDeriv :
      mvfderiv (I := I) f x v = (mfderiv I 𝓘(ℝ) f x) v := rfl
  rw [hLfd_apply, hChristoffel_lhs]
  have hreorg :
      (f x • fderiv ℝ (chartESectionRepr (I := I) α σ ∘ (extChartAt I α).symm)
          (extChartAt I α x) (trivToE (I := I) α x v) +
        fderiv ℝ (f ∘ (extChartAt I α).symm) (extChartAt I α x)
          (trivToE (I := I) α x v) • chartESectionRepr (I := I) α σ x) +
      f x • christoffelCorrection (I := I) g α x
              (chartESectionRepr (I := I) α σ x) v =
      f x • (fderiv ℝ (chartESectionRepr (I := I) α σ ∘ (extChartAt I α).symm)
          (extChartAt I α x) (trivToE (I := I) α x v) +
          christoffelCorrection (I := I) g α x
              (chartESectionRepr (I := I) α σ x) v) +
      fderiv ℝ (f ∘ (extChartAt I α).symm) (extChartAt I α x)
        (trivToE (I := I) α x v) • chartESectionRepr (I := I) α σ x := by
    rw [smul_add]; abel
  rw [hreorg]
  rw [map_add, map_smul, map_smul]
  congr 1
  have htriv_round :
      trivFromE (I := I) α x (chartESectionRepr (I := I) α σ x) = σ x := by
    rw [chartE_section_repr_eq_trivToE]
    exact trivFromE_trivToE (I := I) α
      (chartLeviCivitaGoodSet_mem_baseSet (I := I) hx) (σ x)
  rw [htriv_round]
  rw [← hmf_to_fderiv, ← hextDeriv]

theorem chartLeviCivita_isCovariantDerivativeOn (g : SmoothRiemannianMetric I M)
    (α : M) :
    IsCovariantDerivativeOn (V := (TangentSpace I : M → Type _)) E
      (chartLeviCivita (I := I) g α) (chartLeviCivitaGoodSet (I := I) α) where
  add hσ hσ' hx := chartLeviCivita_add (I := I) g α hσ hσ' hx
  leibniz hσ hf hx := chartLeviCivita_leibniz (I := I) g α hσ hf hx

end Connection
end Geometry
end DifferentialGeometry
