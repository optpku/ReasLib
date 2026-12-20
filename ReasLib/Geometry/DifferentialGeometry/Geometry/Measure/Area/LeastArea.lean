/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Measure.Area.SpanningCompetitors

noncomputable section

open Manifold Set DifferentialGeometry
open DifferentialGeometry.Topology
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

abbrev lipschitzContractibleLoop (g : SmoothRiemannianMetric I M) :=
  {γ : contractibleLoop M // ∃ L : ℝ≥0, ∀ s t,
    riemannianEDistOf g (γ.val s) (γ.val t) ≤ (L : ℝ≥0∞) * edist s t}

/-- Areas of all Lipschitz disks with this boundary, for an arbitrary free loop. -/
def spanningDiskAreas (g : SmoothRiemannianMetric I M) (γ : freeLoop M) : Set ℝ :=
  (fun u : C(closedDisk, M) ↦ riemannianDiskArea g u) '' spanningDiskCompetitors g γ

theorem mem_spanningDiskAreas_iff (g : SmoothRiemannianMetric I M) (γ : freeLoop M) {a : ℝ} :
    a ∈ spanningDiskAreas g γ ↔ ∃ u : DiskCompetitor g γ, riemannianDiskArea g u.1.map = a := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨diskCompetitorOfMem hu, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u.1.map, u.mem, rfl⟩

theorem spanningDiskAreas_bddBelow (g : SmoothRiemannianMetric I M) (γ : freeLoop M) :
    BddBelow (spanningDiskAreas g γ) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨u, _, rfl⟩
  exact riemannianDiskArea_nonneg g u

theorem spanningDiskAreas_eq_empty_of_not_nullhomotopic
    (g : SmoothRiemannianMetric I M) (γ : freeLoop M) (h : ¬ γ.Nullhomotopic) :
    spanningDiskAreas g γ = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨u, hu, _⟩
  exact h (hu.1 ▸ diskTrace_nullhomotopic u)

/-- The infimum is defined independently of a proof of contractibility.
For an empty class of disks the real infimum is zero. -/
def leastSpanningArea (g : SmoothRiemannianMetric I M) (γ : freeLoop M) : ℝ :=
  sInf (spanningDiskAreas g γ)

/-- Area of a family of traces, with the metric varying over the same parameter space. -/
def leastSpanningAreaAlong {T : Type*} (g : T → SmoothRiemannianMetric I M)
    (γ : T → freeLoop M) : T → ℝ :=
  fun t ↦ leastSpanningArea (g t) (γ t)

theorem leastSpanningArea_eq_zero_of_not_nullhomotopic (g : SmoothRiemannianMetric I M)
    {γ : freeLoop M} (h : ¬ γ.Nullhomotopic) : leastSpanningArea g γ = 0 := by
  rw [leastSpanningArea, spanningDiskAreas_eq_empty_of_not_nullhomotopic g γ h, Real.sInf_empty]

theorem leastSpanningArea_nonneg (g : SmoothRiemannianMetric I M) (γ : freeLoop M) :
    0 ≤ leastSpanningArea g γ := by
  unfold leastSpanningArea
  rcases (spanningDiskAreas g γ).eq_empty_or_nonempty with h | h
  · simp [h]
  apply le_csInf h
  rintro _ ⟨u, _, rfl⟩
  exact riemannianDiskArea_nonneg g u

theorem leastSpanningArea_le_competitor (g : SmoothRiemannianMetric I M)
    (γ : freeLoop M) {u : C(closedDisk, M)} (hu : u ∈ spanningDiskCompetitors g γ) :
    leastSpanningArea g γ ≤ riemannianDiskArea g u :=
  csInf_le (spanningDiskAreas_bddBelow g γ) ⟨u, hu, rfl⟩

theorem DiskCompetitor.leastSpanningArea_le {g : SmoothRiemannianMetric I M} {γ : freeLoop M}
    (u : DiskCompetitor g γ) : leastSpanningArea g γ ≤ riemannianDiskArea g u.1.map :=
  leastSpanningArea_le_competitor g γ u.mem

/-- An affine upper bound against every filling passes to their infimum.
Composition uses the multiplicative term and annulus gluing uses the additive one. -/
theorem le_mul_leastSpanningArea_add
    {g : SmoothRiemannianMetric I M} {γ : freeLoop M} {a b c : ℝ}
    (hne : (spanningDiskAreas g γ).Nonempty) (hc : 0 ≤ c)
    (h : ∀ u : DiskCompetitor g γ, a ≤ c * riemannianDiskArea g u.1.map + b) :
    a ≤ c * leastSpanningArea g γ + b := by
  rcases hc.eq_or_lt with rfl | hc
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨u, _⟩ := (mem_spanningDiskAreas_iff g γ).mp hx
    simpa only [zero_mul] using h u
  rw [← sub_le_iff_le_add, mul_comm, ← div_le_iff₀ hc]
  apply le_csInf hne
  intro x hx
  obtain ⟨u, rfl⟩ := (mem_spanningDiskAreas_iff g γ).mp hx
  rw [div_le_iff₀ hc, mul_comm, sub_le_iff_le_add]
  exact h u

theorem leastSpanningArea_constant (g : SmoothRiemannianMetric I M) (q : M) :
    leastSpanningArea g (FreeLoop.constants q) = 0 := by
  apply le_antisymm _ (leastSpanningArea_nonneg g _)
  have hu : ContinuousMap.const closedDisk q ∈ spanningDiskCompetitors g (FreeLoop.constants q) := by
    refine ⟨rfl, 0, fun z w ↦ ?_⟩
    simp only [ContinuousMap.const_apply, riemannianEDistOf_self, ENNReal.coe_zero, zero_mul, le_refl]
  exact (leastSpanningArea_le_competitor g _ hu).trans_eq (riemannianDiskArea_const g q)

def constantLipschitzContractibleLoop (g : SmoothRiemannianMetric I M) (q : M) :
    lipschitzContractibleLoop g :=
  ⟨ContractibleLoop.constants q, 0, fun _ _ => by
    simp only [ContractibleLoop.constants_apply, riemannianEDistOf_self, ENNReal.coe_zero, zero_mul, le_refl]⟩

theorem exists_spanningDisk_area_lt {g : SmoothRiemannianMetric I M} {γ : freeLoop M}
    (hne : (spanningDiskAreas g γ).Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u ∈ spanningDiskCompetitors g γ,
      riemannianDiskArea g u < leastSpanningArea g γ + ε := by
  obtain ⟨a, ⟨u, hu, rfl⟩, ha⟩ := exists_lt_of_csInf_lt hne
    (show leastSpanningArea g γ < leastSpanningArea g γ + ε by linarith)
  exact ⟨u, hu, ha⟩

theorem exists_spanningDiskCompetitors_area_tendsto_leastSpanningArea
    {g : SmoothRiemannianMetric I M} {γ : freeLoop M} (hne : (spanningDiskAreas g γ).Nonempty) :
    ∃ uj : ℕ → C(closedDisk, M), (∀ j, uj j ∈ spanningDiskCompetitors g γ) ∧
      Filter.Tendsto (fun j => riemannianDiskArea g (uj j)) Filter.atTop
        (𝓝 (leastSpanningArea g γ)) := by
  choose u hu hlt using fun j : ℕ =>
    exists_spanningDisk_area_lt hne (ε := 1 / ((j : ℝ) + 1)) (by positivity)
  refine ⟨u, hu, ?_⟩
  have hb (j : ℕ) : |riemannianDiskArea g (u j) - leastSpanningArea g γ| ≤ 1 / ((j : ℝ) + 1) := by
    have h1 : leastSpanningArea g γ ≤ riemannianDiskArea g (u j) :=
      leastSpanningArea_le_competitor g γ (hu j)
    have h2 : riemannianDiskArea g (u j) < leastSpanningArea g γ + 1 / ((j : ℝ) + 1) := hlt j
    rw [abs_le]
    constructor <;> linarith
  have hnorm : Filter.Tendsto
      (fun j : ℕ => ‖riemannianDiskArea g (u j) - leastSpanningArea g γ‖) Filter.atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun j => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [norm_norm]
    simpa only [Real.norm_eq_abs] using hb j
  exact (tendsto_iff_norm_sub_tendsto_zero).mpr hnorm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [FiniteDimensional ℝ E] [CompactSpace M] [T3Space M]

theorem spanningDiskAreas_nonempty [Nonempty M] [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : lipschitzContractibleLoop g) :
    (spanningDiskAreas g γ).Nonempty := by
  obtain ⟨L, hL⟩ := γ.property
  exact (spanningDiskCompetitors_nonempty g hL γ.val.property).image _

theorem leastSpanningArea_isGLB [Nonempty M] [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : lipschitzContractibleLoop g) :
    IsGLB (spanningDiskAreas g γ) (leastSpanningArea g γ) :=
  isGLB_csInf (spanningDiskAreas_nonempty g γ) (spanningDiskAreas_bddBelow g γ)

end DifferentialGeometry.Geometry
