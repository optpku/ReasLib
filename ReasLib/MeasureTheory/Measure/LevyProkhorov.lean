/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import ReasLib.MeasureTheory.Measure.Measurability
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Function.SimpleFuncDense

/-!
# Second countability of the weak topology on probability measures

If a measurable map moves points by at most `δ` outside a set of probability
at most `δ`, its pushforward lies within Lévy–Prokhorov distance `δ` of the
original measure.

On a separable pseudometric space, nearest-point maps to finite parts of a dense
sequence and countable nets of laws on those finite ranges yield second countability
for the Lévy–Prokhorov metric and hence for the weak topology.
-/

public section

open Set Filter Metric
open scoped ENNReal NNReal Topology

namespace MeasureTheory.ProbabilityMeasure

universe u

variable {E : Type u} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace.SeparableSpace E]

/-- Pushing a probability measure forward by a measurable map that is
close to the identity outside a small exceptional set changes it by at most that error in
Lévy-Prokhorov distance. -/
theorem levyProkhorov_dist_map_le_of_close
    (P : ProbabilityMeasure E) {q : E → E} (hq : Measurable q) {s : Set E}
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hclose : ∀ x ∉ s, dist (q x) x ≤ δ)
    (hsmall : (P : Measure E) s ≤ ENNReal.ofReal δ) :
    dist
        (LevyProkhorov.ofMeasure
          (ProbabilityMeasure.mapAEMeasurable P hq.aemeasurable))
        (LevyProkhorov.ofMeasure P) ≤ δ := by
  have hdist :
      levyProkhorovDist
          (((ProbabilityMeasure.mapAEMeasurable P hq.aemeasurable : ProbabilityMeasure E) : Measure E))
          (P : Measure E) ≤ δ := by
    refine levyProkhorovDist_le_of_forall_le
      (μ := ((ProbabilityMeasure.mapAEMeasurable P hq.aemeasurable : ProbabilityMeasure E) : Measure E))
      (ν := (P : Measure E)) hδ ?_
    intro ε B hεδ hB
    have hsle : (P : Measure E) s ≤ ENNReal.ofReal ε := by
      exact hsmall.trans (ENNReal.ofReal_le_ofReal hεδ.le)
    have hsubset : q ⁻¹' B ⊆ Metric.thickening ε B ∪ s := by
      intro x hxB
      by_cases hx : x ∈ s
      · exact Or.inr hx
      · left
        -- outside the bad set, the pushforward stays within the target
        -- thickening because `q` is `δ`-close to the identity and `δ < ε`.
        refine Metric.mem_thickening_iff.mpr ?_
        refine ⟨q x, hxB, ?_⟩
        exact lt_of_le_of_lt (by simpa [dist_comm] using hclose x hx) hεδ
    -- compare the pushed-forward mass of `B` with the original mass of the
    -- `ε`-thickening plus the exceptional-set mass.
    calc
      (((ProbabilityMeasure.mapAEMeasurable P hq.aemeasurable : ProbabilityMeasure E) : Measure E)) B
          = (P : Measure E) (q ⁻¹' B) := by
              rw [ProbabilityMeasure.map_apply' _ hq.aemeasurable hB]
      _ ≤ (P : Measure E) (Metric.thickening ε B ∪ s) := measure_mono hsubset
      _ ≤ (P : Measure E) (Metric.thickening ε B) + (P : Measure E) s := measure_union_le _ _
      _ ≤ (P : Measure E) (Metric.thickening ε B) + ENNReal.ofReal ε := by
            exact add_le_add le_rfl hsle
  -- rewrite the owner metric as the measure-level Lévy-Prokhorov distance.
  simpa [LevyProkhorov.dist_probabilityMeasure_def] using hdist

/-- Once `ProbabilityMeasure E` is known to be separable, the
Lévy-Prokhorov metrization upgrades that separability to second countability automatically. -/
private theorem secondCountable_of_separable
    [TopologicalSpace.SeparableSpace (ProbabilityMeasure E)] :
    SecondCountableTopology (ProbabilityMeasure E) := by
  -- weak convergence is already metrizable on separable Borel spaces, so the
  -- remaining input for second countability is exactly separability of the measure space itself.
  -- Local instance justification (defeq pin): the countably generated uniformity must induce the existing weak topology.
  letI : UniformSpace (ProbabilityMeasure E) :=
    TopologicalSpace.pseudoMetrizableSpaceUniformity (ProbabilityMeasure E)
  -- Local instance justification (proof-local temporary data): the transfer uses countable generation of this chosen uniformity.
  letI :
      (uniformity (ProbabilityMeasure E)).IsCountablyGenerated :=
    TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated
      (ProbabilityMeasure E)
  exact UniformSpace.secondCountable_of_separable (ProbabilityMeasure E)

/-- A finitely ranged quantizer induces a canonical family of
probability measures on `E` by pushing forward probability measures on its finite range. -/
private noncomputable def finiteRangeImage (F : MeasureTheory.SimpleFunc E E) :
    ProbabilityMeasure (Set.range F) → LevyProkhorov (ProbabilityMeasure E) :=
  fun ν ↦
    LevyProkhorov.ofMeasure
      (ProbabilityMeasure.mapAEMeasurable ν continuous_subtype_val.measurable.aemeasurable)

/-- The probability measures supported on the finite range of a
simple-function quantizer admit countable `ε`-nets after passing to the Lévy-Prokhorov model. -/
private theorem exists_countable_net_map_simpleFunc (F : MeasureTheory.SimpleFunc E E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Set (LevyProkhorov (ProbabilityMeasure E)),
      s.Countable ∧
        ∀ P : ProbabilityMeasure E,
          ∃ y ∈ s,
            dist
              (LevyProkhorov.ofMeasure
                (ProbabilityMeasure.mapAEMeasurable P F.measurable.aemeasurable))
              y ≤ ε := by
  classical
  -- Local instance justification (noncanonical choice): enumerate the finite range by a discrete Fin type.
  letI : Fintype (Set.range F) := F.finite_range.fintype
  let e := Fintype.equivFin (Set.range F)
  let toAmbient : Fin (Fintype.card (Set.range F)) → E := fun y ↦ (e.symm y).1
  have htoAmbient : Continuous toAmbient := continuous_of_discreteTopology
  let finiteRangeImage :
      ProbabilityMeasure (Fin (Fintype.card (Set.range F))) →
        LevyProkhorov (ProbabilityMeasure E) :=
    fun ν ↦ LevyProkhorov.ofMeasure (ProbabilityMeasure.mapAEMeasurable ν htoAmbient.measurable.aemeasurable)
  -- The probability measures on the finite discrete range form a compact space.
  have hcont : Continuous finiteRangeImage :=
    LevyProkhorov.continuous_ofMeasure_probabilityMeasure.comp
      (ProbabilityMeasure.continuous_map htoAmbient)
  have hcompact : IsCompact (Set.range finiteRangeImage) := isCompact_range hcont
  obtain ⟨s, _, hsFinite, hsCover⟩ := hcompact.finite_cover_balls hε
  refine ⟨s, hsFinite.countable, ?_⟩
  intro P
  let liftToRange : E → Fin (Fintype.card (Set.range F)) :=
    fun x ↦ e ⟨F x, ⟨x, rfl⟩⟩
  have hliftToRange : Measurable liftToRange := by
    -- Singleton preimages on the finite discrete range are fibers of F.
    refine measurable_to_countable' fun y ↦ ?_
    convert F.measurableSet_fiber (toAmbient y) using 1
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, liftToRange, toAmbient]
    rw [← Equiv.eq_symm_apply]
    exact Subtype.ext_iff
  have hmem :
      LevyProkhorov.ofMeasure
          (ProbabilityMeasure.mapAEMeasurable P F.measurable.aemeasurable) ∈
        Set.range finiteRangeImage := by
    refine ⟨ProbabilityMeasure.mapAEMeasurable P hliftToRange.aemeasurable, ?_⟩
    -- Mapping into the finite range and then into E gives the simple-function pushforward.
    apply congrArg LevyProkhorov.ofMeasure
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map toAmbient (Measure.map liftToRange (P : Measure E)) =
      Measure.map F (P : Measure E)
    rw [Measure.map_map htoAmbient.measurable hliftToRange]
    congr 1
    funext x
    simp [toAmbient, liftToRange]
  rcases mem_iUnion.1 (hsCover hmem) with ⟨y, hy⟩
  rcases mem_iUnion.1 hy with ⟨hyS, hyBall⟩
  exact ⟨y, hyS, le_of_lt (Metric.mem_ball.mp hyBall)⟩

/-- A finite prefix of a dense sequence yields a simple-function
quantizer whose pushforward is close to the original probability measure in Lévy-Prokhorov
distance. -/
private theorem exists_nearestPt_approximation [Nonempty E] {ε : ℝ} (hε : 0 < ε)
    (P : ProbabilityMeasure E) :
    ∃ N : ℕ,
      dist
          (LevyProkhorov.ofMeasure
            (ProbabilityMeasure.mapAEMeasurable P
              ((SimpleFunc.nearestPt (TopologicalSpace.denseSeq E) N).measurable.aemeasurable)))
          (LevyProkhorov.ofMeasure P) < ε := by
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by
    positivity
  let c : ℕ → E := TopologicalSpace.denseSeq E
  let bad : ℕ → Set E := fun n ↦ (Metric.ball (c n) δ)ᶜ
  have hbadMeas : ∀ n, MeasurableSet (bad n) := by
    intro n
    exact (isOpen_ball.measurableSet).compl
  have hbadEmpty : ⋂ n, bad n = (∅ : Set E) := by
    ext x
    constructor
    · intro hx
      rcases Metric.denseRange_iff.1 (TopologicalSpace.denseRange_denseSeq E) x δ hδ with ⟨n, hn⟩
      have hxall : x ∈ bad n := by
        simpa [bad] using mem_iInter.1 hx n
      exact hxall hn
    · intro hx
      simp at hx
  obtain ⟨N, hN⟩ :=
    exists_measure_iInter_lt
      (μ := (P : Measure E))
      (s := bad)
      (hm := fun n ↦ (hbadMeas n).nullMeasurableSet)
      (hε := ENNReal.ofReal_pos.mpr hδ)
      (hfin := ⟨0, measure_ne_top (P : Measure E) _⟩)
      hbadEmpty
  let q : MeasureTheory.SimpleFunc E E := SimpleFunc.nearestPt c N
  have hclose : ∀ x ∉ ⋂ n ≤ N, bad n, dist (q x) x ≤ δ := by
    intro x hx
    simp only [mem_iInter, not_forall, bad, mem_compl_iff, not_not] at hx
    rcases hx with ⟨n, hnN, hnx⟩
    have hnx' : dist x (c n) < δ := hnx
    have hedist :
        edist (q x) x ≤ edist (c n) x :=
      SimpleFunc.edist_nearestPt_le c x hnN
    have hball :
        edist (c n) x < ENNReal.ofReal δ := by
      rw [edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff hδ).2 (by simpa [dist_comm] using hnx')
    have hlt :
        edist (q x) x < ENNReal.ofReal δ := by
      exact lt_of_le_of_lt hedist hball
    have hdist' : dist (q x) x < δ := by
      rw [edist_dist] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff hδ).1 hlt
    exact le_of_lt hdist'
  have hdist :
      dist
          (LevyProkhorov.ofMeasure
            (ProbabilityMeasure.mapAEMeasurable P q.measurable.aemeasurable))
          (LevyProkhorov.ofMeasure P) ≤ δ :=
    levyProkhorov_dist_map_le_of_close
      (E := E) P q.measurable hδ.le hclose hN.le
  refine ⟨N, ?_⟩
  -- the uncovered tail has mass `< ε / 2`, so the quantized measure lies inside
  -- the target `ε`-ball.
  exact lt_of_le_of_lt hdist (by
    dsimp [δ]
    linarith)

/-- The weak topology on `ProbabilityMeasure E` is second countable on
a separable pseudometric space. -/
instance instSecondCountableTopology :
    SecondCountableTopology (ProbabilityMeasure E) := by
  by_cases hE : Nonempty E
  ·
    -- Local instance justification (proof-local temporary data): this branch supplies the nonemptiness needed for a dense sequence.
    letI : Nonempty E := hE
    have hLP :
        SecondCountableTopology (LevyProkhorov (ProbabilityMeasure E)) := by
      refine Metric.secondCountable_of_almost_dense_set fun ε hε ↦ ?_
      let δ : ℝ := ε / 2
      have hδ : 0 < δ := by
        dsimp [δ]
        positivity
      let q : ℕ → MeasureTheory.SimpleFunc E E :=
        fun N ↦ SimpleFunc.nearestPt (TopologicalSpace.denseSeq E) N
      choose s hsCount hsApprox using
        fun N : ℕ ↦ exists_countable_net_map_simpleFunc (E := E) (F := q N) hδ
      refine ⟨⋃ N, s N, Set.countable_iUnion hsCount, ?_⟩
      intro x
      rcases x with ⟨P⟩
      obtain ⟨N, hN⟩ := exists_nearestPt_approximation (E := E) hδ P
      obtain ⟨y, hy, hyDist⟩ := hsApprox N P
      refine ⟨y, mem_iUnion.2 ⟨N, hy⟩, ?_⟩
      -- approximate first by nearest-point quantization, then use the finite-range
      -- `ε / 2`-net and finish with the triangle inequality in the Lévy-Prokhorov metric.
      have hdist : dist (LevyProkhorov.ofMeasure P) y < ε := by
        calc
          dist (LevyProkhorov.ofMeasure P) y
              ≤ dist
                  (LevyProkhorov.ofMeasure P)
                  (LevyProkhorov.ofMeasure
                    (ProbabilityMeasure.mapAEMeasurable P (q N).measurable.aemeasurable)) +
                dist
                  (LevyProkhorov.ofMeasure
                    (ProbabilityMeasure.mapAEMeasurable P (q N).measurable.aemeasurable))
                  y := dist_triangle _ _ _
          _ < δ + δ := by
            exact add_lt_add_of_lt_of_le (by simpa [dist_comm] using hN) hyDist
          _ = ε := by
            dsimp [δ]
            ring
      exact hdist.le
    -- Local instance justification (proof-local temporary data): transfer through the homeomorphism uses second countability of the Lévy–Prokhorov model.
    letI : SecondCountableTopology (LevyProkhorov (ProbabilityMeasure E)) := hLP
    exact (LevyProkhorov.probabilityMeasureHomeomorph (Ω := E)).isEmbedding.secondCountableTopology
  · have hEmpty : IsEmpty (ProbabilityMeasure E) := by
      refine ⟨fun P ↦ ?_⟩
      exact hE P.nonempty
    -- Local instance justification (proof-local temporary data): in the empty branch the probability space has an empty countable basis.
    letI : IsEmpty (ProbabilityMeasure E) := hEmpty
    infer_instance

end MeasureTheory.ProbabilityMeasure
