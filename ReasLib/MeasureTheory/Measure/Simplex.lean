/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-!
# Volumes of positive simplices

The nonnegative vectors whose coordinates sum to at most `a` form a measurable
simplex. For `a ≥ 0`, its real Lebesgue volume in dimension `m` is `a ^ m / m!`.
The proof slices along the first coordinate and integrates the volumes of the
lower-dimensional sections. The file also gives formulas for finite reindexing,
coordinate translations, and reflection of shifted simplices.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Interval

noncomputable section

namespace MeasureTheory

/-- The positive-simplex sublevel set in `Fin m → ℝ` is measurable. -/
theorem measurableSet_positiveSimplex (m : ℕ) (a : ℝ) :
    MeasurableSet {z : Fin m → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ a} := by
  have hnonneg : MeasurableSet {z : Fin m → ℝ | ∀ i, 0 ≤ z i} := by
    -- Proof comment: the coordinatewise nonnegativity constraint is the finite intersection of
    -- the measurable half-spaces `{z | 0 ≤ z i}`.
    rw [show {z : Fin m → ℝ | ∀ i, 0 ≤ z i} = ⋂ i, {z : Fin m → ℝ | 0 ≤ z i} by
      ext z
      simp]
    exact MeasurableSet.iInter fun i ↦ measurable_pi_apply i measurableSet_Ici
  have hsum : MeasurableSet {z : Fin m → ℝ | ∑ i, z i ≤ a} := by
    -- Proof comment: the prefix-sum map is measurable, so its closed sublevel sets are
    -- measurable as well.
    exact (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i) measurableSet_Iic
  -- Proof comment: the simplex sublevel set is the intersection of the nonnegativity region and
  -- the sum sublevel.
  simpa [Set.ofPred_and] using hnonneg.inter hsum

/-- A positive-simplex sublevel with negative threshold is empty, so
its Lebesgue measure vanishes. -/
theorem volumeReal_positiveSimplex_eq_zero_of_neg
    (m : ℕ) (a : ℝ) (ha : a < 0) :
    volume.real {z : Fin m → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ a} = 0 := by
  have hEmpty :
      {z : Fin m → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ a} = (∅ : Set (Fin m → ℝ)) := by
    ext z
    constructor
    · intro hz
      rcases hz with ⟨hz_nonneg, hz_sum⟩
      have hsum_nonneg : 0 ≤ ∑ i, z i := by
        refine Finset.sum_nonneg ?_
        intro i hi
        exact hz_nonneg i
      linarith
    · simp
  -- Proof comment: once the simplex set is identified with the empty set, its real measure is
  -- zero by definition.
  rw [hEmpty]
  simp

/-- Splitting off the first coordinate with
`MeasurableEquiv.piFinSuccAbove` rewrites positive-simplex membership into the head/tail form
needed for the later slicing argument. -/
theorem positiveSimplex_piFinSuccAbove_symm_mem_iff
    (m : ℕ) (a x : ℝ) (y : Fin m → ℝ) :
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm (x, y) ∈
      {z : Fin (m + 1) → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ a}) ↔
      0 ≤ x ∧ (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ a - x := by
  -- Proof comment: `piFinSuccAbove` isolates the zeroth coordinate, and the total sum splits as
  -- the head `x` plus the sum over the remaining `m` coordinates.
  constructor
  · intro hz
    rcases hz with ⟨hz_nonneg, hz_sum⟩
    refine ⟨hz_nonneg 0, ?_, ?_⟩
    · intro i
      simpa using hz_nonneg i.succ
    · simpa [Fin.sum_univ_succ, le_sub_iff_add_le, add_comm, add_left_comm, add_assoc] using hz_sum
  · rintro ⟨hx, hy, hsum⟩
    refine ⟨?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · simpa using hx
      · intro j
        simpa using hy j
    · simpa [Fin.sum_univ_succ, le_sub_iff_add_le, add_comm, add_left_comm, add_assoc] using hsum

/-- Transporting the positive simplex through
`MeasurableEquiv.piFinSuccAbove` produces the stable head/tail product-side set used in the
Fubini argument. -/
theorem positiveSimplexTransport_preimage_eq
    (m : ℕ) (a : ℝ) :
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm ⁻¹'
        {z : Fin (m + 1) → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ a}) =
      {p : ℝ × (Fin m → ℝ) | 0 ≤ p.1 ∧ (∀ i, 0 ≤ p.2 i) ∧ ∑ i, p.2 i ≤ a - p.1} := by
  -- Proof comment: membership in the transported set is exactly the head/tail simplex condition
  -- from `positiveSimplex_piFinSuccAbove_symm_mem_iff`.
  ext p
  rcases p with ⟨x, y⟩
  simpa [Set.mem_preimage] using positiveSimplex_piFinSuccAbove_symm_mem_iff m a x y

/-- The fiber of the head/tail simplex set over a fixed first
coordinate is either the lower-dimensional simplex with threshold `a - x` or the empty set. -/
theorem positiveSimplexSection_preimage_eq
    (m : ℕ) (a x : ℝ) :
    Prod.mk x ⁻¹'
        {p : ℝ × (Fin m → ℝ) | 0 ≤ p.1 ∧ (∀ i, 0 ≤ p.2 i) ∧ ∑ i, p.2 i ≤ a - p.1} =
      if 0 ≤ x then
        {y : Fin m → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ a - x}
      else ∅ := by
  -- Proof comment: once the first coordinate is frozen to `x`, only the sign of `x` determines
  -- whether any fiber remains; the surviving fiber is the lower-dimensional simplex section.
  ext y
  by_cases hx : 0 ≤ x
  · simp [hx]
  · simp [hx]

/-- The real volume of a head/tail fiber is the simplex-section
integrand supported on `Set.Icc 0 a`. -/
theorem positiveSimplexSection_real_eq_indicator
    (m : ℕ) (a x : ℝ) :
    volume.real
        (Prod.mk x ⁻¹'
          {p : ℝ × (Fin m → ℝ) | 0 ≤ p.1 ∧ (∀ i, 0 ≤ p.2 i) ∧ ∑ i, p.2 i ≤ a - p.1}) =
      (Set.Icc (0 : ℝ) a).indicator
        (fun x ↦ volume.real {y : Fin m → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ a - x}) x := by
  -- Proof comment: the `x < 0` fibers are empty, the `0 ≤ x ≤ a` fibers are the lower-dimensional
  -- simplices themselves, and the `x > a` fibers have negative threshold so their volume is zero.
  by_cases hx : 0 ≤ x
  · rw [positiveSimplexSection_preimage_eq, ite_eq_left hx]
    by_cases hxa : x ≤ a
    · rw [Set.indicator_of_mem (by exact ⟨hx, hxa⟩)]
    · have hax : a - x < 0 := by
        linarith
      have hx_not_mem : x ∉ Set.Icc (0 : ℝ) a := by
        simp [Set.mem_Icc, hx, hxa]
      rw [volumeReal_positiveSimplex_eq_zero_of_neg m (a - x) hax]
      rw [Set.indicator_of_notMem hx_not_mem]
  · rw [positiveSimplexSection_preimage_eq, ite_eq_right hx]
    have hx_not_mem : x ∉ Set.Icc (0 : ℝ) a := by
      simp [Set.mem_Icc, hx]
    rw [Set.indicator_of_notMem hx_not_mem]
    simp

/-- Slicing the `(m + 1)`-dimensional positive simplex by its first
coordinate turns its real volume into a one-dimensional interval integral of the lower-dimensional
simplex sections. -/
theorem positiveSimplexReal_succ_eq_intervalIntegral
    (m : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    volume.real {z : Fin (m + 1) → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ a} =
      ∫ x in 0..a,
        volume.real {y : Fin m → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ a - x} := by
  let simplex : Set (Fin (m + 1) → ℝ) :=
    {z : Fin (m + 1) → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ a}
  let headTailSet : Set (ℝ × (Fin m → ℝ)) :=
    {p : ℝ × (Fin m → ℝ) | 0 ≤ p.1 ∧ (∀ i, 0 ≤ p.2 i) ∧ ∑ i, p.2 i ≤ a - p.1}
  let e : (ℝ × (Fin m → ℝ)) ≃ᵐ (Fin (m + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
  have hem : MeasurePreserving e := by
    exact (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm _
  have hsimplex : MeasurableSet simplex := by
    -- Proof comment: the ambient simplex sublevel is measurable by the earlier finite-dimensional
    -- simplex measurability lemma.
    simpa [simplex] using measurableSet_positiveSimplex (m + 1) a
  have htransport : e ⁻¹' simplex = headTailSet := by
    -- Proof comment: freeze the product-side transport once so the main proof never unfolds
    -- `piFinSuccAbove` again.
    simpa [e, simplex, headTailSet] using positiveSimplexTransport_preimage_eq m a
  have hheadTail : MeasurableSet headTailSet := by
    -- Proof comment: the transported head/tail set is measurable because it is the preimage of
    -- the measurable simplex under the measurable equivalence.
    rw [← htransport]
    exact hsimplex.preimage e.measurable
  have hsimplex_subset_box :
      simplex ⊆ Set.Icc (fun _ ↦ (0 : ℝ)) (fun _ ↦ a) := by
    -- Proof comment: each simplex coordinate is nonnegative and bounded by the full coordinate
    -- sum, which itself is bounded by `a`.
    intro z hz
    rcases hz with ⟨hz_nonneg, hz_sum⟩
    refine ⟨hz_nonneg, ?_⟩
    intro i
    have hcoord_le_sum : z i ≤ ∑ j, z j := by
      simpa using Finset.single_le_sum (fun j _ ↦ hz_nonneg j) (Finset.mem_univ i)
    linarith
  have hboxFinite :
      (volume : Measure (Fin (m + 1) → ℝ)) (Set.Icc (fun _ ↦ (0 : ℝ)) (fun _ ↦ a)) ≠ ⊤ := by
    -- Proof comment: the enclosing box `[0,a]^(m+1)` has finite Lebesgue volume.
    rw [Real.volume_Icc_pi]
    simp
  have hsimplexFinite : (volume : Measure (Fin (m + 1) → ℝ)) simplex ≠ ⊤ :=
    measure_ne_top_of_subset hsimplex_subset_box hboxFinite
  have hheadTailFinite : (volume : Measure (ℝ × (Fin m → ℝ))) headTailSet ≠ ⊤ := by
    -- Proof comment: transport through the volume-preserving equivalence preserves the simplex's
    -- finite measure.
    rw [← htransport, ← Measure.map_apply e.measurable hsimplex, hem.map_eq]
    exact hsimplexFinite
  have hindicator :
      Integrable (headTailSet.indicator (fun _ : ℝ × (Fin m → ℝ) ↦ (1 : ℝ)))
        (volume : Measure (ℝ × (Fin m → ℝ))) := by
    -- Proof comment: the indicator of a measurable finite-measure set is integrable.
    exact (integrableOn_const hheadTailFinite).integrable_indicator hheadTail
  have hsection_indicator :
      ∀ x : ℝ,
        ∫ y, headTailSet.indicator (fun _ : ℝ × (Fin m → ℝ) ↦ (1 : ℝ)) (x, y)
            ∂(volume : Measure (Fin m → ℝ)) =
          volume.real (Prod.mk x ⁻¹' headTailSet) := by
    intro x
    have hsection_eq :
        (fun y : Fin m → ℝ ↦ headTailSet.indicator (fun _ : ℝ × (Fin m → ℝ) ↦ (1 : ℝ)) (x, y)) =
          (Prod.mk x ⁻¹' headTailSet).indicator (fun _ : Fin m → ℝ ↦ (1 : ℝ)) := by
      -- Proof comment: evaluating the product-side indicator at fixed `x` is exactly the
      -- indicator of the `x`-fiber.
      funext y
      simp [Set.indicator, Set.mem_preimage]
    have hsection_meas :
        MeasurableSet (Prod.mk x ⁻¹' headTailSet) := by
      -- Proof comment: the section formula is explicit, so its measurability reduces to the
      -- measurable simplex sections and the empty-set branch.
      rw [show Prod.mk x ⁻¹' headTailSet =
          Prod.mk x ⁻¹'
            {p : ℝ × (Fin m → ℝ) | 0 ≤ p.1 ∧ (∀ i, 0 ≤ p.2 i) ∧ ∑ i, p.2 i ≤ a - p.1} by
          rfl]
      rw [positiveSimplexSection_preimage_eq]
      by_cases hx : 0 ≤ x
      · simpa [hx] using measurableSet_positiveSimplex m (a - x)
      · simp [hx]
    simpa [hsection_eq, Pi.one_def] using
      (integral_indicator_one
        (μ := (volume : Measure (Fin m → ℝ)))
        (s := Prod.mk x ⁻¹' headTailSet)
        hsection_meas)
  have hsection_interval :
      ∀ x : ℝ,
        volume.real (Prod.mk x ⁻¹' headTailSet) =
          (Set.Icc (0 : ℝ) a).indicator
            (fun x ↦ volume.real {y : Fin m → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ a - x}) x := by
    -- Proof comment: package the fiber volume into the exact outer integrand supported on
    -- `[0,a]`.
    intro x
    simpa [headTailSet] using positiveSimplexSection_real_eq_indicator m a x
  have hinterval :
      ∫ x in Set.Ioc (0 : ℝ) a,
          volume.real {y : Fin m → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ a - x}
            ∂(volume : Measure ℝ) =
        ∫ x in 0..a,
          volume.real {y : Fin m → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ a - x} := by
    -- Proof comment: convert the outer set integral on the half-open interval to the standard
    -- interval integral over `0..a`.
    have htmp :
        ∫ x in 0..a,
            volume.real {y : Fin m → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ a - x}
              ∂(volume : Measure ℝ) =
          ∫ x in Set.uIoc (0 : ℝ) a,
            volume.real {y : Fin m → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ a - x}
              ∂(volume : Measure ℝ) := by
      rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
      simp [ha]
    simpa [Set.uIoc_of_le ha] using htmp.symm
  -- Route correction: replace the earlier `Measure.prod_apply`/`ENNReal.toReal` approach by a
  -- transported indicator integral, then apply Fubini once and rewrite the fibers explicitly.
  calc
    volume.real simplex = ∫ z, simplex.indicator (fun _ : Fin (m + 1) → ℝ ↦ (1 : ℝ)) z
        ∂(volume : Measure (Fin (m + 1) → ℝ)) := by
          simpa only [Pi.one_def] using
            (integral_indicator_one
              (μ := (volume : Measure (Fin (m + 1) → ℝ)))
              (s := simplex)
              hsimplex).symm
    _ =
        ∫ p,
          simplex.indicator (fun _ : Fin (m + 1) → ℝ ↦ (1 : ℝ)) (e p)
            ∂(volume : Measure (ℝ × (Fin m → ℝ))) := by
          rw [← hem.integral_comp' (simplex.indicator
            (fun _ : Fin (m + 1) → ℝ ↦ (1 : ℝ)))]
    _ =
        ∫ p,
          headTailSet.indicator (fun _ : ℝ × (Fin m → ℝ) ↦ (1 : ℝ)) p
            ∂(volume : Measure (ℝ × (Fin m → ℝ))) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
          have hpiff : e p ∈ simplex ↔ p ∈ headTailSet := by
            rcases p with ⟨x, y⟩
            simpa [e, simplex, headTailSet] using
              positiveSimplex_piFinSuccAbove_symm_mem_iff m a x y
          by_cases hp : p ∈ headTailSet
          · have hpe : e p ∈ simplex := hpiff.mpr hp
            simp [Set.indicator, hp, hpe]
          · have hpe : e p ∉ simplex := by
              intro hpe
              exact hp (hpiff.mp hpe)
            simp [Set.indicator, hp, hpe]
    _ =
        ∫ x, ∫ y,
          headTailSet.indicator (fun _ : ℝ × (Fin m → ℝ) ↦ (1 : ℝ)) (x, y)
            ∂(volume : Measure (Fin m → ℝ)) ∂(volume : Measure ℝ) := by
          rw [Measure.volume_eq_prod, integral_prod _ hindicator]
    _ = ∫ x, volume.real (Prod.mk x ⁻¹' headTailSet) ∂(volume : Measure ℝ) := by
          refine integral_congr_ae (Filter.Eventually.of_forall hsection_indicator)
    _ =
        ∫ x,
          (Set.Icc (0 : ℝ) a).indicator
            (fun x ↦ volume.real {y : Fin m → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ a - x}) x
            ∂(volume : Measure ℝ) := by
          refine integral_congr_ae (Filter.Eventually.of_forall hsection_interval)
    _ =
        ∫ x in Set.Icc (0 : ℝ) a,
          volume.real {y : Fin m → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ a - x}
            ∂(volume : Measure ℝ) := by
          rw [integral_indicator measurableSet_Icc]
    _ =
        ∫ x in Set.Ioc (0 : ℝ) a,
          volume.real {y : Fin m → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ a - x}
            ∂(volume : Measure ℝ) := by
          rw [integral_Icc_eq_integral_Ioc]
    _ =
        ∫ x in 0..a,
          volume.real {y : Fin m → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ a - x} := hinterval

/-- The `m`-dimensional positive simplex with threshold `a ≥ 0` has
real volume `a^m / m!`. -/
theorem volumeReal_positiveSimplex_eq_pow_div_factorial
    (m : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    volume.real {z : Fin m → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ a} =
      a ^ m / (Nat.factorial m : ℝ) := by
  induction m generalizing a with
  | zero =>
      -- Proof comment: in dimension `0`, the simplex is the unique point, whose volume is `1`.
      have hset :
          {z : Fin 0 → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ a} = Set.univ := by
        ext z
        simp [ha]
      rw [hset]
      have huniv :
          (Set.univ : Set (Fin 0 → ℝ)) =
            Set.Icc (fun _ : Fin 0 ↦ (0 : ℝ)) (fun _ : Fin 0 ↦ (1 : ℝ)) := by
        ext z
        simp
      rw [huniv, measureReal_def, Real.volume_Icc_pi]
      simp
  | succ m hm =>
      rw [positiveSimplexReal_succ_eq_intervalIntegral m a ha]
      have hsection :
          ∀ᵐ x ∂(volume : Measure ℝ),
            x ∈ Set.uIoc (0 : ℝ) a →
              volume.real {y : Fin m → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ a - x} =
                (a - x) ^ m / (Nat.factorial m : ℝ) := by
        -- Proof comment: every section over the interval `0 < x ≤ a` has a nonnegative
        -- threshold, so the induction hypothesis applies pointwise.
        filter_upwards with x hx
        have hx' : x ∈ Set.Ioc (0 : ℝ) a := by
          simpa [Set.uIoc_of_le ha] using hx
        exact hm (a - x) (by linarith [hx'.2])
      rw [intervalIntegral.integral_congr_ae hsection]
      have hcomp :
          ∫ x in 0..a, (a - x) ^ m = ∫ x in 0..a, x ^ m := by
        simpa using
          (intervalIntegral.integral_comp_sub_left (f := fun x : ℝ ↦ x ^ m) (a := (0 : ℝ))
            (b := a) a)
      calc
        ∫ x in 0..a, (a - x) ^ m / (Nat.factorial m : ℝ) =
            (∫ x in 0..a, (a - x) ^ m) / (Nat.factorial m : ℝ) := by
              rw [intervalIntegral.integral_div]
        _ = (∫ x in 0..a, x ^ m) / (Nat.factorial m : ℝ) := by
              rw [hcomp]
        _ = (a ^ (m + 1) / (m + 1 : ℝ)) / (Nat.factorial m : ℝ) := by
              rw [integral_pow]
              ring
        _ = a ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by
              have hm1_ne : (m + 1 : ℝ) ≠ 0 := by
                exact_mod_cast Nat.succ_ne_zero m
              have hfact_ne : (Nat.factorial m : ℝ) ≠ 0 := by
                exact_mod_cast Nat.factorial_ne_zero m
              rw [Nat.factorial_succ, Nat.cast_mul]
              field_simp [hm1_ne, hfact_ne]
              rw [Nat.cast_add, Nat.cast_one]

/-- The sum of the indicator vector of a finite subset of `Fin m`
equals the subset cardinality. -/
private theorem indicatorFinsetOne_sum (m : ℕ) (s : Finset (Fin m)) :
    ∑ i : Fin m, (if i ∈ s then (1 : ℝ) else 0) = s.card := by
  -- Proof comment: extending the constant function `1` by zero outside `s` turns the full sum
  -- into the sum over the subset itself.
  rw [Finset.sum_ite_mem_eq]
  simp

/-- Translating by the indicator vector of `s` identifies the simplex
intersection with the coordinate lower bounds `1 ≤ z i` as a smaller-threshold simplex. -/
theorem positiveSimplex_shift_preimage
    (m : ℕ) (s : Finset (Fin m)) (t : ℝ) :
    let simplex : ℝ → Set (Fin m → ℝ) :=
      fun a ↦ {z : Fin m → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ a}
    (fun z : Fin m → ℝ ↦ z + fun i ↦ if i ∈ s then 1 else 0) ⁻¹'
        (simplex t ∩ ⋂ i ∈ s, {z : Fin m → ℝ | 1 ≤ z i}) =
      simplex (t - (s.card : ℝ)) := by
  dsimp
  ext z
  constructor
  · intro hz
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter] at hz ⊢
    rcases hz with ⟨hz_simplex, hz_lower⟩
    constructor
    · intro i
      by_cases hi : i ∈ s
      · -- Proof comment: on constrained coordinates, subtracting the unit shift leaves a
        -- nonnegative coordinate because the translated point lies in `{z | 1 ≤ z i}`.
        have hcoord : 1 ≤ z i + 1 := by
          simpa [hi] using hz_lower i hi
        linarith
      · -- Proof comment: outside `s`, the translation does not change the coordinate.
        simpa [hi] using hz_simplex.1 i
    · -- Proof comment: the shift adds exactly `s.card` to the total sum.
      have hsum_le : ∑ i, (z i + if i ∈ s then 1 else 0) ≤ t := hz_simplex.2
      have hsum_split :
          ∑ i, (z i + if i ∈ s then 1 else 0) =
            ∑ i, z i + ∑ i : Fin m, (if i ∈ s then (1 : ℝ) else 0) := by
        simp [Finset.sum_add_distrib]
      rw [hsum_split, indicatorFinsetOne_sum] at hsum_le
      linarith
  · intro hz
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter] at hz ⊢
    rcases hz with ⟨hz_nonneg, hz_sum⟩
    constructor
    · constructor
      · intro i
        by_cases hi : i ∈ s
        · -- Proof comment: on coordinates in `s`, translation adds `1` to a nonnegative entry.
          have hz_i : 0 ≤ z i := hz_nonneg i
          have : 0 ≤ z i + 1 := by
            linarith
          simpa [hi] using this
        · -- Proof comment: outside `s`, the translated coordinate is unchanged.
          simpa [hi] using hz_nonneg i
      · -- Proof comment: adding the indicator vector raises the total sum by `s.card`.
        have hsum_split :
            ∑ i, (z i + if i ∈ s then 1 else 0) =
              ∑ i, z i + ∑ i : Fin m, (if i ∈ s then (1 : ℝ) else 0) := by
          simp [Finset.sum_add_distrib]
        rw [hsum_split, indicatorFinsetOne_sum]
        linarith
    · intro i hi
      -- Proof comment: every shifted coordinate in `s` is at least `1`.
      have hz_i : 0 ≤ z i := hz_nonneg i
      have : 1 ≤ z i + 1 := by
        linarith
      simpa [hi] using this

/-- The translated simplex intersection has the same real volume as the
smaller-threshold simplex obtained after subtracting the indicator shift. -/
theorem volumeReal_positiveSimplex_shift
    (m : ℕ) (s : Finset (Fin m)) (t : ℝ) :
    volume.real
        ({z : Fin m → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ t} ∩
          ⋂ i ∈ s, {z : Fin m → ℝ | 1 ≤ z i}) =
      volume.real {z : Fin m → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ t - (s.card : ℝ)} := by
  -- Proof comment: translation preserves Lebesgue measure, and the previous lemma identifies the
  -- translated preimage with the smaller simplex.
  rw [measureReal_def]
  rw [← measure_preimage_add_right
    (volume : Measure (Fin m → ℝ))
    (fun i : Fin m ↦ if i ∈ s then 1 else 0)
    ({z : Fin m → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ t} ∩
      ⋂ i ∈ s, {z : Fin m → ℝ | 1 ≤ z i})]
  rw [positiveSimplex_shift_preimage]
  rw [measureReal_def]

open Set

/-- The finite coordinate sum is measurable on `ι → ℝ`. -/
private theorem prefixSum_measurable_fintype (ι : Type*) [Fintype ι] :
    Measurable (fun z : ι → ℝ ↦ ∑ i, z i) := by
  -- a finite sum of measurable coordinate projections is measurable.
  refine Finset.measurable_sum Finset.univ ?_
  intro i hi
  exact measurable_pi_apply i

/-- The nonnegative simplex sublevel is measurable on every finite
function space. -/
theorem measurableSet_positiveSimplex_fintype (ι : Type*) [Fintype ι] (a : ℝ) :
    MeasurableSet {z : ι → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ a} := by
  have hnonneg : MeasurableSet {z : ι → ℝ | ∀ i, 0 ≤ z i} := by
    rw [show {z : ι → ℝ | ∀ i, 0 ≤ z i} = ⋂ i, {z : ι → ℝ | 0 ≤ z i} by
      ext z
      simp]
    exact MeasurableSet.iInter fun i ↦ measurable_pi_apply i measurableSet_Ici
  have hsum : MeasurableSet {z : ι → ℝ | ∑ i, z i ≤ a} := by
    exact (prefixSum_measurable_fintype ι) measurableSet_Iic
  -- the simplex is an intersection of the nonnegative orthant with a sum sublevel.
  simpa [ofPred_and] using hnonneg.inter hsum

/-- Reindexing a positive simplex along a finite equivalence preserves
its real volume formula. -/
theorem volumeReal_positiveSimplex_fintype
    (ι : Type*) [Fintype ι] (a : ℝ) (ha : 0 ≤ a) :
    volume.real {z : ι → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ a} =
      a ^ Fintype.card ι / (Nat.factorial (Fintype.card ι) : ℝ) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let E : (Fin (Fintype.card ι) → ℝ) ≃ᵐ (ι → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e
  have hmap : (volume.map E) = (volume : Measure (ι → ℝ)) := by
    -- reindexing a finite product by `equivFin` is volume preserving.
    simpa [E, e] using
      (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : ι ↦ ℝ) e).map_eq
  have hmeas :
      MeasurableSet {z : ι → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ a} :=
    measurableSet_positiveSimplex_fintype ι a
  have hpreimageE :
      E ⁻¹' {z : ι → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ a} =
        {z : Fin (Fintype.card ι) → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ a} := by
    -- after reindexing, the coordinate inequalities and total sum are identical.
    ext z
    simp only [Set.mem_preimage, mem_ofPred_eq]
    constructor
    · rintro ⟨hz_nonneg, hz_sum⟩
      constructor
      · intro i
        have hzi : 0 ≤ E z (e i) := hz_nonneg (e i)
        simpa [E, e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast] using hzi
      · have hsum :
            ∑ i : ι, E z i = ∑ j : Fin (Fintype.card ι), z j := by
          calc
            ∑ i : ι, E z i = ∑ i : ι, z (e.symm i) := by
                refine Finset.sum_congr rfl ?_
                intro i hi
                simpa [E, e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
            _ = ∑ j : Fin (Fintype.card ι), z j := by
                simpa using (e.sum_comp fun i : ι ↦ z (e.symm i)).symm
        simpa [hsum] using hz_sum
    · rintro ⟨hz_nonneg, hz_sum⟩
      constructor
      · intro i
        have hzi : 0 ≤ z (e.symm i) := hz_nonneg (e.symm i)
        simpa [E, e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast] using hzi
      · have hsum :
            ∑ i : ι, E z i = ∑ j : Fin (Fintype.card ι), z j := by
          calc
            ∑ i : ι, E z i = ∑ i : ι, z (e.symm i) := by
                refine Finset.sum_congr rfl ?_
                intro i hi
                simpa [E, e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
            _ = ∑ j : Fin (Fintype.card ι), z j := by
                simpa using (e.sum_comp fun i : ι ↦ z (e.symm i)).symm
        simpa [hsum] using hz_sum
  calc
    volume.real {z : ι → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ a}
        = (volume.map E).real {z : ι → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ a} := by
            simp [hmap]
    _ = volume.real (E ⁻¹' {z : ι → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ a}) := by
          rw [MeasureTheory.map_measureReal_apply E.measurable hmeas]
    _ = volume.real {z : Fin (Fintype.card ι) → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ a} := by
          rw [hpreimageE]
    _ = a ^ Fintype.card ι / (Nat.factorial (Fintype.card ι) : ℝ) := by
          simpa using volumeReal_positiveSimplex_eq_pow_div_factorial (Fintype.card ι) a ha

/-- Shifting every coordinate by `ε` turns a translated simplex into a
standard nonnegative simplex with smaller threshold. -/
theorem shiftedPositiveSimplex_preimage
    (ι : Type*) [Fintype ι] (ε t : ℝ) :
    (fun z : ι → ℝ ↦ z + fun _ ↦ ε) ⁻¹'
        {z : ι → ℝ | (∀ i, ε ≤ z i) ∧ ∑ i, z i ≤ t} =
      {z : ι → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ t - (Fintype.card ι : ℝ) * ε} := by
  ext z
  simp only [Set.mem_preimage, mem_ofPred_eq, Pi.add_apply]
  have hsum_shift :
      ∑ i, (z i + ε) = ∑ i, z i + (Fintype.card ι : ℝ) * ε := by
    -- adding the same shift in every coordinate raises the simplex sum by
    -- `card(ι) * ε`.
    rw [Finset.sum_add_distrib]
    simp [Finset.card_univ, mul_comm]
  constructor
  · rintro ⟨hz_lower, hz_sum⟩
    constructor
    · intro i
      linarith [hz_lower i]
    · rw [hsum_shift] at hz_sum
      linarith
  · rintro ⟨hz_nonneg, hz_sum⟩
    constructor
    · intro i
      linarith [hz_nonneg i]
    · rw [hsum_shift]
      linarith

/-- Shifted positive simplices are measurable on every finite
function space. -/
theorem measurableSet_shiftedPositiveSimplex
    (ι : Type*) [Fintype ι] (ε t : ℝ) :
    MeasurableSet {z : ι → ℝ | (∀ i, ε ≤ z i) ∧ ∑ i, z i ≤ t} := by
  have hlower : MeasurableSet {z : ι → ℝ | ∀ i, ε ≤ z i} := by
    -- the coordinate lower bounds form a finite intersection of measurable
    -- half-spaces.
    rw [show {z : ι → ℝ | ∀ i, ε ≤ z i} = ⋂ i, {z : ι → ℝ | ε ≤ z i} by
      ext z
      simp]
    exact MeasurableSet.iInter fun i ↦ measurable_pi_apply i measurableSet_Ici
  have hsum : MeasurableSet {z : ι → ℝ | ∑ i, z i ≤ t} := by
    -- the total coordinate sum is measurable on every finite function space.
    exact (prefixSum_measurable_fintype ι) measurableSet_Iic
  simpa [ofPred_and] using hlower.inter hsum

/-- A shifted positive simplex has the translated positive-simplex
volume predicted by the simplex threshold. -/
theorem volumeReal_shiftedPositiveSimplex
    (ι : Type*) [Fintype ι] (ε t : ℝ) (hε : 0 ≤ ε) (ht : (Fintype.card ι : ℝ) * ε ≤ t) :
    volume.real {z : ι → ℝ | (∀ i, ε ≤ z i) ∧ ∑ i, z i ≤ t} =
      (t - (Fintype.card ι : ℝ) * ε) ^ Fintype.card ι /
        (Nat.factorial (Fintype.card ι) : ℝ) := by
  have hε_nonneg : 0 ≤ ε := hε
  have hthreshold : 0 ≤ t - (Fintype.card ι : ℝ) * ε := by
    linarith [hε_nonneg, ht]
  calc
    volume.real {z : ι → ℝ | (∀ i, ε ≤ z i) ∧ ∑ i, z i ≤ t}
        = volume.real
            ((fun z : ι → ℝ ↦ z + fun _ ↦ ε) ⁻¹'
              {z : ι → ℝ | (∀ i, ε ≤ z i) ∧ ∑ i, z i ≤ t}) := by
              -- translation by the constant vector `ε` preserves Lebesgue volume.
              rw [measureReal_def]
              rw [← measure_preimage_add_right
                (volume : Measure (ι → ℝ))
                (fun _ ↦ ε)
                {z : ι → ℝ | (∀ i, ε ≤ z i) ∧ ∑ i, z i ≤ t}]
              rw [measureReal_def]
    _ = volume.real {z : ι → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ t - (Fintype.card ι : ℝ) * ε} := by
          rw [shiftedPositiveSimplex_preimage]
    _ = (t - (Fintype.card ι : ℝ) * ε) ^ Fintype.card ι /
          (Nat.factorial (Fintype.card ι) : ℝ) := by
          exact volumeReal_positiveSimplex_fintype ι _ hthreshold

/-- Negating every coordinate preserves the volume of a shifted
positive simplex. -/
theorem volumeReal_negShiftedPositiveSimplex
    (ι : Type*) [Fintype ι] (ε t : ℝ) :
    volume.real {z : ι → ℝ | (∀ i, ε ≤ -z i) ∧ ∑ i, -z i ≤ t} =
      volume.real {z : ι → ℝ | (∀ i, ε ≤ z i) ∧ ∑ i, z i ≤ t} := by
  let A : Set (ι → ℝ) := {z : ι → ℝ | (∀ i, ε ≤ -z i) ∧ ∑ i, -z i ≤ t}
  let B : Set (ι → ℝ) := {z : ι → ℝ | (∀ i, ε ≤ z i) ∧ ∑ i, z i ≤ t}
  have hmeasB : MeasurableSet B := measurableSet_shiftedPositiveSimplex ι ε t
  have hpreimage : (fun z : ι → ℝ ↦ -z) ⁻¹' B = A := by
    -- negating the coordinates swaps the two shifted simplex descriptions exactly.
    ext z
    simp [A, B]
  have hmap : (volume.map (fun z : ι → ℝ ↦ -z)) = (volume : Measure (ι → ℝ)) := by
    -- coordinatewise negation is a measure-preserving linear isometry.
    have hneg : MeasurePreserving (fun x : ℝ ↦ -x) := by
      refine ⟨measurable_neg, ?_⟩
      simpa using Real.map_volume_mul_left (a := -1) (by norm_num)
    exact (volume_preserving_pi (fun _ : ι ↦ hneg)).map_eq
  calc
    volume.real A = (volume.map (fun z : ι → ℝ ↦ -z)).real B := by
      rw [MeasureTheory.map_measureReal_apply measurable_neg hmeasB, hpreimage]
    _ = volume.real B := by
      simp [hmap]

end MeasureTheory
