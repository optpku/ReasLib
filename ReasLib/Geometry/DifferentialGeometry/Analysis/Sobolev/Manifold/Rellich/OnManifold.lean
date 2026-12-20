/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Manifold.Rellich.Compactness

/-!
# Rellich compactness on a compact boundaryless manifold

Apply the scalar theorem to all the localized fields on one common
subsequence. The chart norm controls both the function and its gradient.
A finite sum of local Cauchy estimates then gives convergence in the
Riemannian measure.
-/

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold Function
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.Chart

open DifferentialGeometry.Integral.Measure (chartAtlasPOU chartAtlasPOUFinset)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [T2Space M] [CompactSpace M] [I.Boundaryless]

local notation "Eu" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

private def localized (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    (α : M) (u : M → ℝ) : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
  chartPushedRaw I α (fun x => (chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) x * u x)

private lemma cauchy_on_chartTarget_of_tendsto
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (α : M) (u : ℕ → M → ℝ) {v : Eu → ℝ}
    (h : TendstoInLp p (volume.restrict (chartNeighborhood (I := I) α))
      (fun n => localized I α (u n)) v) :
    Tendsto (fun jk : ℕ × ℕ =>
      eLpNorm (localized I α (fun x => u jk.1 x - u jk.2 x)) p
        (volume.restrict (chartTargetEuclid (I := I) α))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    h.tendsto_eLpNorm_sub_pair (fun _ => zero_le) ?_
  intro jk
  dsimp only
  have hz (n : ℕ) : tsupport (localized I α (u n)) ⊆ chartNeighborhood (I := I) α :=
    chartPushedRaw_pou_mul_tsupport_subset_chartNeighborhood (I := I) α (u n)
  have hs : tsupport (localized I α (u jk.1) - localized I α (u jk.2)) ⊆
      chartNeighborhood (I := I) α := (tsupport_sub (localized I α (u jk.1)) (localized I α (u jk.2))).trans
    (union_subset (hz _) (hz _))
  have hid : localized I α (fun x => u jk.1 x - u jk.2 x) =
      localized I α (u jk.1) - localized I α (u jk.2) := by
    unfold localized
    simp_rw [mul_sub, chartPushedRaw_sub]
    rfl
  rw [hid, ← eLpNorm_indicator_eq_eLpNorm_restrict
    (chartNeighborhood_isOpen (I := I) α).measurableSet.nullMeasurableSet,
    Set.indicator_eq_self.mpr (fun _ hx => hs (subset_tsupport _ hx))]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

private lemma exists_chart_subseq [NeZero (Module.finrank ℝ E)] (α : M)
    {p : ℝ} (hp_one : 1 < p)
    {u : ℕ → M → ℝ}
    (hu : ∀ n, MemWkpChart (I := I) 1 (ENNReal.ofReal p) (u n))
    {R : ℝ} (hb : ∀ n, wkpNormChart (I := I) 1 (ENNReal.ofReal p) (u n) ≤ ENNReal.ofReal R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w : Eu → ℝ, MemLp w (ENNReal.ofReal p)
      (volume.restrict (chartNeighborhood (I := I) α)) ∧
      Tendsto (fun n => eLpNorm (localized I α (u (φ n)) - w) (ENNReal.ofReal p)
        (volume.restrict (chartNeighborhood (I := I) α))) atTop (𝓝 0) := by
  have hp : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp_one.le
  have hopen := chartNeighborhood_isOpen (I := I) α
  have hm (n : ℕ) : DeGiorgi.MemW01p (ENNReal.ofReal p) (localized I α (u n))
      (chartNeighborhood (I := I) α) :=
    memW01p_chartPushedRaw_pou_mul_chartNeighborhood (I := I) hp_one (hu n) α
  have hboth (n : ℕ) := (Euclidean.wkpNorm_one_of_witness hp hopen
    (Classical.choose (hm n).2)).symm.trans_le
      ((wkpNorm_chartPushedRaw_pou_mul_chartNeighborhood_le hp (hu n) α).trans (hb n))
  exact rellich_kondrachov_W01p_seq (R := R) (u := fun n => localized I α (u n))
    hopen (chartNeighborhood_isBounded (I := I) α) hp ENNReal.ofReal_ne_top hm
    (fun n => (le_add_right le_rfl).trans (hboth n))
    (fun n => (le_add_left le_rfl).trans (hboth n))

theorem rellich_kondrachov_chart_seq
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [NeZero (Module.finrank ℝ E)]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    {p : ℝ} (hp_one : 1 < p)
    {u : ℕ → M → ℝ}
    (hu_meas : ∀ n, Measurable (u n))
    (hu_mem : ∀ n, MemWkpChart (I := I) (M := M) 1 (ENNReal.ofReal p) (u n))
    {R : ℝ}
    (hu_bdd : ∀ n, wkpNormChart (I := I) (M := M) 1 (ENNReal.ofReal p) (u n) ≤
      ENNReal.ofReal R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ u_lim : M → ℝ,
        MemLp u_lim (ENNReal.ofReal p)
          (DifferentialGeometry.Integral.Measure.riemannianMeasure (I := I) g
            (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M)) ∧
        Filter.Tendsto
          (fun j => eLpNorm (fun x => u (φ j) x - u_lim x) (ENNReal.ofReal p)
            (DifferentialGeometry.Integral.Measure.riemannianMeasure (I := I) g
              (DifferentialGeometry.Integral.Measure.chartAtlasPOU I M)))
          Filter.atTop (𝓝 0) := by
  classical
  let S := chartAtlasPOUFinset (I := I) (M := M)
  have hp : 1 ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp_one.le
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨hp⟩
  obtain ⟨φ, w, hφ, hw, ht⟩ := exists_diagonal_extraction_lp
    (μ := fun α : S => volume.restrict (chartNeighborhood (I := I) α.val))
    (p := ENNReal.ofReal p) (s := fun (α : S) n => localized I α.val (u n)) (by
      intro α ψ _
      exact exists_chart_subseq (I := I) (u := u ∘ ψ) (R := R) α.val hp_one
        (fun n => hu_mem (ψ n)) (fun n => hu_bdd (ψ n)))
  obtain ⟨v, hv⟩ := exists_tendstoInLp_of_chartPushedRaw_cauchy g
    (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top (u := u ∘ φ) (fun n => hu_meas (φ n))
    (fun n => memLp_riemannianMeasure_of_memWkpChart g hp ENNReal.ofReal_ne_top
      (hu_meas (φ n)) (hu_mem (φ n))) (by
    intro α hα
    let a : S := ⟨α, hα⟩
    apply cauchy_on_chartTarget_of_tendsto (I := I) (v := w a) (p := ENNReal.ofReal p) α (u ∘ φ)
    exact tendstoInLp_iff_tendsto_eLpNorm.mpr
      ⟨fun n => (memW01p_chartPushedRaw_pou_mul_chartNeighborhood (I := I)
        hp_one (hu_mem (φ n)) α).1.1, hw a, ht a⟩)
  exact ⟨φ, hφ, v, hv.memLp, hv.tendsto_eLpNorm⟩

end DifferentialGeometry.Analysis.Sobolev.Chart
