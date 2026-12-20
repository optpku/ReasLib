/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Support
public import ReasLib.MeasureTheory.Measure.Measurability
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.TightNormed

/-!
# Approximation by finitely supported probability measures

Every probability measure on `ℝ` is a weak limit of finitely supported laws.
The approximations round to a finite grid on an expanding interval and send
the remaining points to zero. Their Lévy–Prokhorov distance from the original
law is bounded by the maximum of the grid spacing and a tail probability,
both of which tend to zero.
-/

public section

open Filter MeasureTheory
open scoped Topology

noncomputable section

namespace MeasureTheory

/-- The quantizer `gridQuantizer n` rounds points inside `[-(n + 1), n + 1]` down
to the mesh `(n + 1)⁻¹` and sends the outside tail to `0`. -/
private def gridQuantizer (n : ℕ) : ℝ → ℝ :=
  let m : ℕ := n + 1
  Set.piecewise {x : ℝ | |x| ≤ m}
    (fun x => ((⌊(m : ℝ) * (x + m)⌋₊ : ℕ) : ℝ) / m - m)
    (fun _ => 0)

/-- The quantizer `gridQuantizer n` is measurable. -/
private theorem gridQuantizer_measurable (n : ℕ) : Measurable (gridQuantizer n) := by
  let m : ℕ := n + 1
  have hfloor : Measurable fun x : ℝ => ⌊(m : ℝ) * (x + m)⌋₊ :=
    Nat.measurable_floor.comp (measurable_const.mul (measurable_id.add measurable_const))
  have hcore : Measurable fun x : ℝ => ((⌊(m : ℝ) * (x + m)⌋₊ : ℕ) : ℝ) / m - m := by
    -- Proof comment: the floor term is measurable, and casting/countable codomains preserve
    -- measurability before the final affine rescaling.
    exact (((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp hfloor).div_const m).sub
      measurable_const
  have hset : MeasurableSet {x : ℝ | |x| ≤ m} :=
    measurableSet_le continuous_abs.measurable measurable_const
  simpa [gridQuantizer, m] using hcore.piecewise hset measurable_const

/-- The quantizer `gridQuantizer n` has finite image. -/
private theorem gridQuantizer_range_finite (n : ℕ) : (Set.range (gridQuantizer n)).Finite := by
  let m : ℕ := n + 1
  refine Set.Finite.subset
    ((Set.finite_singleton 0).union
      (Set.Finite.image (fun k : ℕ => (k : ℝ) / m - m) (Set.finite_Icc 0 (2 * m ^ 2)))) ?_
  intro y hy
  rcases hy with ⟨x, rfl⟩
  by_cases hx : |x| ≤ n + 1
  · right
    refine ⟨⌊(m : ℝ) * (x + m)⌋₊, ?_, ?_⟩
    · -- Proof comment: inside the truncation window the floor index stays between `0` and
      -- the endpoint `2 * (n + 1)^2`.
      refine Set.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩
      have hx_left : -(m : ℝ) ≤ x := by
        simpa [m] using (abs_le.mp hx).1
      have hx_right : x ≤ m := by
        simpa [m] using (abs_le.mp hx).2
      have hxm_nonneg : 0 ≤ x + m := by
        linarith
      have hbound : (m : ℝ) * (x + m) ≤ (2 * m ^ 2 : ℕ) := by
        have hxm_le : x + m ≤ 2 * m := by
          linarith
        have hm_nonneg : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
        calc
          (m : ℝ) * (x + m) ≤ (m : ℝ) * (2 * m) := by
            exact mul_le_mul_of_nonneg_left hxm_le hm_nonneg
          _ = (2 * m ^ 2 : ℕ) := by
            norm_num [pow_two, mul_assoc, mul_left_comm, mul_comm]
      exact Nat.floor_le_of_le hbound
    · have hxmem : x ∈ {x : ℝ | |x| ≤ m} := by
        simpa [m] using hx
      rw [gridQuantizer]
      rw [Set.piecewise_eq_of_mem _ _ _ hxmem]
  · have hxmem : x ∉ {x : ℝ | |x| ≤ m} := by
      simpa [m] using hx
    left
    rw [gridQuantizer]
    rw [Set.piecewise_eq_of_notMem _ _ _ hxmem]
    simp

/-- Inside the truncation window, `gridQuantizer n` moves points by at
most the mesh size `(n + 1)⁻¹`. -/
private theorem gridQuantizer_dist_le (n : ℕ) {x : ℝ} (hx : |x| ≤ n + 1) :
    dist (gridQuantizer n x) x ≤ 1 / (n + 1 : ℝ) := by
  let m : ℕ := n + 1
  have hm : (0 : ℝ) < m := by
    exact_mod_cast Nat.succ_pos n
  have h_nonneg : 0 ≤ (m : ℝ) * (x + m) := by
    have hx_left : -(m : ℝ) ≤ x := by
      simpa [m] using (abs_le.mp hx).1
    nlinarith [show (0 : ℝ) ≤ (m : ℝ) by exact Nat.cast_nonneg m]
  have h_floor :
      |((⌊(m : ℝ) * (x + m)⌋₊ : ℕ) : ℝ) - (m : ℝ) * (x + m)| ≤ 1 := by
    -- Proof comment: the floor coordinate differs from its real input by at most one unit.
    simpa using (Nat.abs_floor_sub_le h_nonneg)
  have h_div :
      |(((⌊(m : ℝ) * (x + m)⌋₊ : ℕ) : ℝ) - (m : ℝ) * (x + m)) / m| ≤ 1 / (m : ℝ) := by
    have hm_nonneg : 0 ≤ (m : ℝ) := hm.le
    have := div_le_div_of_nonneg_right h_floor hm_nonneg
    simpa [abs_div, abs_of_nonneg hm_nonneg, abs_of_pos hm] using this
  have hxmem : x ∈ {x : ℝ | |x| ≤ m} := by
    simpa [m] using hx
  have h_eq :
      (((⌊(m : ℝ) * (x + m)⌋₊ : ℕ) : ℝ) - (m : ℝ) * (x + m)) / m =
        gridQuantizer n x - x := by
    have hm_ne : (m : ℝ) ≠ 0 := by
      positivity
    have hgrid :
        gridQuantizer n x = ((⌊(m : ℝ) * (x + m)⌋₊ : ℕ) : ℝ) / m - m := by
      rw [gridQuantizer]
      rw [Set.piecewise_eq_of_mem _ _ _ hxmem]
    -- Proof comment: after expanding the quantizer formula, the difference is exactly the scaled
    -- floor error from the previous step.
    rw [hgrid]
    field_simp [hm_ne]
    ring
  rw [Real.dist_eq, ← h_eq]
  simpa [m] using h_div

/-- Pushing a probability measure forward by `gridQuantizer n`
produces a finitely supported measure. -/
private theorem support_map_gridQuantizer_finite (P : ProbabilityMeasure ℝ) (n : ℕ) :
    (((ProbabilityMeasure.mapAEMeasurable P (gridQuantizer_measurable n).aemeasurable :
        ProbabilityMeasure ℝ) : Measure ℝ).support).Finite := by
  let q := gridQuantizer n
  have hfinite : (Set.range q).Finite := gridQuantizer_range_finite n
  have hclosed : IsClosed (Set.range q) := hfinite.isClosed
  have hae :
      Set.range q ∈
        ae ((ProbabilityMeasure.mapAEMeasurable P (gridQuantizer_measurable n).aemeasurable :
          ProbabilityMeasure ℝ) : Measure ℝ) := by
    -- Proof comment: the pushforward is carried entirely by the finite image of the quantizer.
    rw [mem_ae_iff]
    rw [ProbabilityMeasure.map_apply' _ (gridQuantizer_measurable n).aemeasurable
      hclosed.measurableSet.compl]
    simp [q]
  exact hfinite.subset
    (((ProbabilityMeasure.mapAEMeasurable P (gridQuantizer_measurable n).aemeasurable :
        ProbabilityMeasure ℝ) : Measure ℝ).support_subset_of_isClosed hclosed hae)

/-- If a measurable map moves points by at most `δ` outside a set of
`P`-mass at most `δ`, then its pushforward law stays within Lévy-Prokhorov distance `δ` of `P`. -/
theorem levyProkhorovDist_map_le_of_close
    {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    (P : ProbabilityMeasure α) {q : α → α} (hq : Measurable q)
    {δ : ℝ} (hδ : 0 ≤ δ) {s : Set α} (_hs : MeasurableSet s)
    (hclose : ∀ x, x ∉ s → dist (q x) x ≤ δ)
    (hsmall : (P : Measure α) s ≤ ENNReal.ofReal δ) :
    levyProkhorovDist
      (((ProbabilityMeasure.mapAEMeasurable P hq.aemeasurable : ProbabilityMeasure α) : Measure α))
      (P : Measure α) ≤ δ := by
  refine levyProkhorovDist_le_of_forall_le
    (μ := ((ProbabilityMeasure.mapAEMeasurable P hq.aemeasurable : ProbabilityMeasure α) : Measure α))
    (ν := (P : Measure α)) hδ ?_
  intro ε B hεδ hB
  have hsle : (P : Measure α) s ≤ ENNReal.ofReal ε :=
    hsmall.trans (ENNReal.ofReal_le_ofReal hεδ.le)
  have hsubset : q ⁻¹' B ⊆ Metric.thickening ε B ∪ s := by
    -- Proof comment: away from the bad set `s`, every preimage point lands inside the
    -- `ε`-thickening because the map is `δ`-close to the identity and `δ < ε`.
    intro x hxB
    by_cases hx : x ∈ s
    · exact Or.inr hx
    · left
      refine Metric.mem_thickening_iff.mpr ⟨q x, hxB, ?_⟩
      simpa [dist_comm] using lt_of_le_of_lt (hclose x hx) hεδ
  calc
    (((ProbabilityMeasure.mapAEMeasurable P hq.aemeasurable : ProbabilityMeasure α) : Measure α)) B
        = (P : Measure α) (q ⁻¹' B) := by
      rw [ProbabilityMeasure.map_apply' _ hq.aemeasurable hB]
    _ ≤ (P : Measure α) (Metric.thickening ε B ∪ s) := measure_mono hsubset
    _ ≤ (P : Measure α) (Metric.thickening ε B) + (P : Measure α) s := measure_union_le _ _
    _ ≤ (P : Measure α) (Metric.thickening ε B) + ENNReal.ofReal ε := by
      exact add_le_add le_rfl hsle

/-- The tail masses `P {x | n < ‖x‖}` vanish along `n → ∞`. -/
private theorem tendsto_tailMass_toReal_zero (P : ProbabilityMeasure ℝ) :
    Tendsto (fun n : ℕ ↦ ((P : Measure ℝ) {x : ℝ | (n : ℝ) < ‖x‖}).toReal) atTop (𝓝 0) := by
  have htight : IsTightMeasureSet ({(P : Measure ℝ)} : Set (Measure ℝ)) :=
    MeasureTheory.isTightMeasureSet_singleton
  have htail : Tendsto (fun r : ℝ ↦ (P : Measure ℝ) {x : ℝ | r < ‖x‖}) atTop (𝓝 0) := by
    -- Proof comment: a singleton of probability measures is tight, so the tail masses decay to
    -- zero along expanding norm thresholds.
    simpa using (MeasureTheory.tendsto_measure_norm_gt_of_isTightMeasureSet htight)
  have htailSeq :
      Tendsto (fun n : ℕ ↦ (P : Measure ℝ) {x : ℝ | (n : ℝ) < ‖x‖}) atTop (𝓝 0) := by
    simpa only using! htail.comp tendsto_natCast_atTop_atTop
  rw [← ENNReal.toReal_zero]
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htailSeq

/-- The quantized pushforward measure is close to `P` in
Lévy-Prokhorov distance, with error controlled by the mesh size and the discarded tail mass. -/
private theorem dist_map_gridQuantizer_le
    (P : ProbabilityMeasure ℝ) (n : ℕ) :
    dist
        (LevyProkhorov.ofMeasure
          (ProbabilityMeasure.mapAEMeasurable P (gridQuantizer_measurable n).aemeasurable))
        (LevyProkhorov.ofMeasure P) ≤
      max (1 / (n + 1 : ℝ)) (((P : Measure ℝ) {x : ℝ | (n : ℝ) < ‖x‖}).toReal) := by
  have hsmall :
      (P : Measure ℝ) {x : ℝ | (n : ℝ) < ‖x‖} ≤
        ENNReal.ofReal
          (max (1 / (n + 1 : ℝ)) (((P : Measure ℝ) {x : ℝ | (n : ℝ) < ‖x‖}).toReal)) := by
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hdist :
      levyProkhorovDist
          (((ProbabilityMeasure.mapAEMeasurable P (gridQuantizer_measurable n).aemeasurable :
              ProbabilityMeasure ℝ) : Measure ℝ))
          (P : Measure ℝ) ≤
        max (1 / (n + 1 : ℝ)) (((P : Measure ℝ) {x : ℝ | (n : ℝ) < ‖x‖}).toReal) := by
    refine levyProkhorovDist_map_le_of_close P (gridQuantizer_measurable n) ?_
      (show MeasurableSet {x : ℝ | (n : ℝ) < ‖x‖} from
        measurableSet_lt measurable_const measurable_norm)
      ?_ hsmall
    · positivity
    · intro x hx
      have hx' : |x| ≤ n + 1 := by
        by_contra h'
        exact hx (show (n : ℝ) < ‖x‖ by
          linarith [show (n + 1 : ℝ) < ‖x‖ by simpa [not_le] using h'])
      exact le_trans (gridQuantizer_dist_le n hx') (le_max_left _ _)
  simpa [LevyProkhorov.dist_probabilityMeasure_def] using hdist

-- Proof sketch: approximate `P` by discrete probability measures obtained from quantizing the
-- real line into finer and finer partitions, then show their laws converge weakly to `P`.
/-- Every probability measure on `ℝ` is the weak limit of a
sequence of finitely supported probability measures. -/
theorem _root_.exists_tendsto_probabilityMeasure_with_finite_support
    (P : ProbabilityMeasure ℝ) :
    ∃ Ps : ℕ → ProbabilityMeasure ℝ,
      (∀ n, ((Ps n : Measure ℝ).support).Finite) ∧
      Tendsto Ps atTop (𝓝 P) := by
  let Ps : ℕ → ProbabilityMeasure ℝ :=
    fun n ↦ ProbabilityMeasure.mapAEMeasurable P (gridQuantizer_measurable n).aemeasurable
  refine ⟨Ps, ?_, ?_⟩
  · -- Proof comment: each quantizer has finite image, so the pushforward support is finite.
    intro n
    exact support_map_gridQuantizer_finite P n
  · have htailReal : Tendsto
        (fun n : ℕ ↦ ((P : Measure ℝ) {x : ℝ | (n : ℝ) < ‖x‖}).toReal) atTop (𝓝 0) :=
      tendsto_tailMass_toReal_zero P
    have hbound :
        ∀ n,
          dist (LevyProkhorov.ofMeasure (Ps n)) (LevyProkhorov.ofMeasure P) ≤
            max (1 / (n + 1 : ℝ)) (((P : Measure ℝ) {x : ℝ | (n : ℝ) < ‖x‖}).toReal) := by
      intro n
      simpa [Ps] using dist_map_gridQuantizer_le P n
    have hstep : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hmax :
        Tendsto
          (fun n : ℕ ↦ max (1 / (n + 1 : ℝ)) (((P : Measure ℝ) {x : ℝ | (n : ℝ) < ‖x‖}).toReal))
          atTop (𝓝 0) := by
      simpa using hstep.max htailReal
    have hdist0 :
        Tendsto (fun n ↦ dist (LevyProkhorov.ofMeasure (Ps n)) (LevyProkhorov.ofMeasure P))
          atTop (𝓝 0) := by
      -- Proof comment: the Lévy-Prokhorov distance is squeezed by the mesh size and the tail mass.
      refine squeeze_zero (fun n ↦ dist_nonneg) hbound hmax
    have hLP : Tendsto (fun n ↦ LevyProkhorov.ofMeasure (Ps n)) atTop
        (𝓝 (LevyProkhorov.ofMeasure P)) :=
      tendsto_iff_dist_tendsto_zero.2 hdist0
    -- Proof comment: transport the metric convergence on the Lévy-Prokhorov model back to the
    -- usual topology on `ProbabilityMeasure ℝ`.
    simpa only using!
      (LevyProkhorov.continuous_toMeasure_probabilityMeasure.tendsto
        (LevyProkhorov.ofMeasure P)).comp hLP

end MeasureTheory
