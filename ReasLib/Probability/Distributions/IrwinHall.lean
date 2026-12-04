/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.NNReal.Lemmas
import ReasLib.MeasureTheory.Measure.Simplex
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Irwin–Hall distribution function

This file computes the probability that the sum of `m` independent uniform
coordinates on `[0, 1]` is at most a nonnegative threshold `t`. The result is
the alternating sum of `(-1)^k (m.choose k) (t - k)^m / m!` for
`0 ≤ k ≤ ⌊t⌋`. Inclusion-exclusion on the unit cube expresses the sublevel
volume in terms of translated simplices.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal

noncomputable section

namespace ProbabilityTheory

/-- The finite-prefix sum map on `Fin n → ℝ` is measurable. -/
private theorem prefixSum_measurable (n : ℕ) :
    Measurable (fun z : Fin n → ℝ ↦ ∑ i, z i) := by
  -- Proof comment: a finite sum of measurable coordinate projections is measurable.
  refine Finset.measurable_sum Finset.univ ?_
  intro i hi
  exact measurable_pi_apply i

/-- The finite product of the restricted unit-interval measures is
ambient Lebesgue measure restricted to the cube `[0,1]^m`. -/
private theorem unitIntervalPi_eq_volumeRestrictCube (m : ℕ) :
    Measure.pi (fun _ : Fin m ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) =
      (volume : Measure (Fin m → ℝ)).restrict (Set.Icc (fun _ ↦ 0) (fun _ ↦ 1)) := by
  -- Proof comment: rewrite the finite product of restricted one-dimensional measures as the
  -- restriction of the ambient product measure to the product cube, then identify the product
  -- cube with the coordinatewise interval `Set.Icc`.
  calc
    Measure.pi (fun _ : Fin m ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) =
        (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)).restrict
          (Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) := by
          change Measure.pi (fun _ : Fin m ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) =
            (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)).restrict
              (Set.univ.pi fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1)
          simpa using
            (Measure.restrict_pi_pi
              (μ := fun _ : Fin m ↦ (volume : Measure ℝ))
              (s := fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1)).symm
    _ = (volume : Measure (Fin m → ℝ)).restrict (Set.Icc (fun _ ↦ 0) (fun _ ↦ 1)) := by
          rw [← MeasureTheory.volume_pi]
          simp [Set.pi_univ_Icc]

/-- The sum of the subset-indicator vector on `Fin m` is the
cardinality of the subset. -/
private theorem indicatorFinsetOne_sum (m : ℕ) (s : Finset (Fin m)) :
    ∑ i : Fin m, (if i ∈ s then (1 : ℝ) else 0) = s.card := by
  -- Proof comment: extending the constant function `1` by zero outside `s` turns the full
  -- `Fin m`-sum into the sum over the finite subset itself.
  rw [Finset.sum_ite_mem_eq]
  simp

/-- Translating by the subset-indicator vector identifies the
intersection of the positive simplex with the coordinate constraints `1 ≤ z i` for `i ∈ s` with a
smaller-threshold positive simplex. -/
private theorem positiveSimplex_shift_preimage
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
      · -- Proof comment: on the constrained coordinates, subtracting the unit shift keeps the
        -- point nonnegative because the translated point lies in `{z | 1 ≤ z i}`.
        have hcoord : 1 ≤ z i + 1 := by
          simpa [hi] using hz_lower i hi
        linarith
      · -- Proof comment: outside `s`, the translation does not change the coordinate.
        simpa [hi] using hz_simplex.1 i
    · -- Proof comment: the shift adds exactly `s.card` to the total sum, so the threshold drops
      -- from `t` to `t - s.card`.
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
        · -- Proof comment: outside `s`, the translated point has the original coordinate.
          simpa [hi] using hz_nonneg i
      · -- Proof comment: adding the indicator vector raises the total sum by exactly `s.card`,
        -- so the translated point stays below the original threshold `t`.
        have hsum_split :
            ∑ i, (z i + if i ∈ s then 1 else 0) =
              ∑ i, z i + ∑ i : Fin m, (if i ∈ s then (1 : ℝ) else 0) := by
          simp [Finset.sum_add_distrib]
        rw [hsum_split, indicatorFinsetOne_sum]
        linarith
    · intro i hi
      -- Proof comment: every shifted coordinate in `s` is at least `1` because the unshifted
      -- coordinate is nonnegative.
      have hz_i : 0 ≤ z i := hz_nonneg i
      have : 1 ≤ z i + 1 := by
        linarith
      simpa [hi] using this

/-- A translated simplex intersection has the same Lebesgue measure as
the smaller-threshold simplex obtained by subtracting the indicator-vector shift. -/
private theorem positiveSimplexShift_real
    (m : ℕ) (s : Finset (Fin m)) (t : ℝ) :
    volume.real
        ({z : Fin m → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ t} ∩
          ⋂ i ∈ s, {z : Fin m → ℝ | 1 ≤ z i}) =
      volume.real {z : Fin m → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ t - (s.card : ℝ)} := by
  -- Proof comment: translating by the subset-indicator vector preserves Lebesgue measure on
  -- `ℝ^m`, and the previous set-level lemma identifies the translated preimage with the smaller
  -- simplex.
  rw [measureReal_def]
  rw [← measure_preimage_add_right
    (volume : Measure (Fin m → ℝ))
    (fun i : Fin m ↦ if i ∈ s then 1 else 0)
    ({z : Fin m → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ t} ∩
      ⋂ i ∈ s, {z : Fin m → ℝ | 1 ≤ z i})]
  rw [positiveSimplex_shift_preimage]
  rw [measureReal_def]

/-- The open unit cube is the complement of the union of the
coordinatewise bad half-spaces `{z | 1 ≤ z i}`. -/
private theorem unitCubeOpen_eq_diff_badCoords (m : ℕ) :
    (Set.univ.pi fun _ : Fin m ↦ Set.Iio (1 : ℝ)) =
      (Set.univ : Set (Fin m → ℝ)) \
        ⋃ i ∈ (Finset.univ : Finset (Fin m)), {z : Fin m → ℝ | 1 ≤ z i} := by
  -- Proof comment: every coordinate lies in `Iio 1` exactly when no coordinate lies in the bad
  -- half-space `Ici 1`.
  ext z
  simp

/-- Inside the positive simplex, replacing the closed upper cube face
`z i ≤ 1` by the open face `z i < 1` does not change the ambient real volume. -/
private theorem positiveSimplexClosedUpperCube_real (m : ℕ) (a : ℝ) :
    volume.real
        ({z : Fin m → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ a} ∩
          Set.Icc (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1)) =
      volume.real
        ({z : Fin m → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ a} ∩
          Set.univ.pi (fun _ : Fin m ↦ Set.Iio (1 : ℝ))) := by
  let simplex : Set (Fin m → ℝ) := {z : Fin m → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ a}
  have hclosed :
      simplex ∩ Set.Icc (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) =
        simplex ∩ Set.Iic (fun _ : Fin m ↦ (1 : ℝ)) := by
    -- Proof comment: simplex membership already contains the lower-coordinate inequalities
    -- `0 ≤ z i`, so intersecting with the closed cube only adds the upper bounds `z i ≤ 1`.
    ext z
    constructor
    · intro hz
      rcases hz with ⟨hz_simplex, hz_cube⟩
      exact ⟨hz_simplex, fun i ↦ hz_cube.2 i⟩
    · intro hz
      rcases hz with ⟨hz_simplex, hz_upper⟩
      exact ⟨hz_simplex, ⟨hz_simplex.1, hz_upper⟩⟩
  have hcube_ae :
      Set.univ.pi (fun _ : Fin m ↦ Set.Iio (1 : ℝ)) =ᵐ[(volume : Measure (Fin m → ℝ))]
        Set.Iic (fun _ : Fin m ↦ (1 : ℝ)) := by
    -- Proof comment: product Lebesgue measure does not see the upper boundary of the cube.
    simpa [MeasureTheory.volume_pi] using
      (Measure.univ_pi_Iio_ae_eq_Iic
        (μ := fun _ : Fin m ↦ (volume : Measure ℝ))
        (f := fun _ : Fin m ↦ (1 : ℝ)))
  have hinter_ae :
      (Set.inter simplex (Set.univ.pi (fun _ : Fin m ↦ Set.Iio (1 : ℝ)))) =ᵐ[
          (volume : Measure (Fin m → ℝ))]
        (Set.inter simplex (Set.Iic (fun _ : Fin m ↦ (1 : ℝ)))) :=
    ae_eq_set_inter .rfl hcube_ae
  -- Proof comment: after intersecting with the simplex, the closed and open upper-cube spellings
  -- are almost everywhere equal, so their real volumes coincide.
  calc
    volume.real (simplex ∩ Set.Icc (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1)) =
        volume.real (simplex ∩ Set.Iic (fun _ : Fin m ↦ (1 : ℝ))) := by
          rw [hclosed]
    _ = volume.real (simplex ∩ Set.univ.pi (fun _ : Fin m ↦ Set.Iio (1 : ℝ))) := by
          exact congrArg ENNReal.toReal (measure_congr hinter_ae).symm

/-- After normalizing the product law to ambient volume, the cube
sublevel becomes a finite alternating sum of shifted positive-simplex volumes. -/
private theorem unitIntervalPrefixSumSublevel_real_as_simplexMeasureSum (m : ℕ) (t : NNReal) :
    (Measure.pi (fun _ : Fin m ↦ volume.restrict (Set.Icc (0 : ℝ) 1))).real {z | ∑ i, z i ≤ (t : ℝ)} =
      ∑ k ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) *
          volume.real {z : Fin m → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ (t : ℝ) - k} := by
  let simplex : Set (Fin m → ℝ) := {z : Fin m → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ (t : ℝ)}
  let bad : Fin m → Set (Fin m → ℝ) := fun i ↦ {z : Fin m → ℝ | 1 ≤ z i}
  let μ : Measure (Fin m → ℝ) := (volume : Measure (Fin m → ℝ)).restrict simplex
  have hprefixMeas : MeasurableSet {z : Fin m → ℝ | ∑ i, z i ≤ (t : ℝ)} :=
    (prefixSum_measurable m) measurableSet_Iic
  have hbadMeas : ∀ i : Fin m, MeasurableSet (bad i) := by
    -- Proof comment: each bad-coordinate half-space is a measurable coordinate projection
    -- preimage of `Ici 1`.
    intro i
    exact measurable_pi_apply i measurableSet_Ici
  have hUnionMeas :
      MeasurableSet (⋃ i ∈ (Finset.univ : Finset (Fin m)), bad i) := by
    -- Proof comment: the bad-coordinate union is finite, so measurability is preserved.
    exact Finset.measurableSet_biUnion _ fun i _ ↦ hbadMeas i
  have hsimplex_subset_box :
      simplex ⊆ Set.Icc (fun _ ↦ (0 : ℝ)) (fun _ ↦ (t : ℝ)) := by
    intro z hz
    rcases hz with ⟨hz_nonneg, hz_sum⟩
    refine ⟨hz_nonneg, ?_⟩
    intro i
    have hcoord_le_sum : z i ≤ ∑ j, z j := by
      simpa using
        Finset.single_le_sum (fun j _ ↦ hz_nonneg j) (Finset.mem_univ i)
    linarith
  have hboxFinite :
      ((volume : Measure (Fin m → ℝ))
        (Set.Icc (fun _ ↦ (0 : ℝ)) (fun _ ↦ (t : ℝ)))) ≠ ⊤ := by
    -- Proof comment: the ambient cube `[0,t]^m` has finite product Lebesgue measure.
    rw [Real.volume_Icc_pi]
    simp
  have hsimplexFinite : (volume : Measure (Fin m → ℝ)) simplex ≠ ⊤ :=
    measure_ne_top_of_subset hsimplex_subset_box hboxFinite
  have hμFinite : μ Set.univ ≠ ⊤ := by
    simpa [μ, Measure.restrict_apply MeasurableSet.univ] using hsimplexFinite
  have hpowSplit :
      ∑ s ∈ (Finset.univ : Finset (Fin m)).powerset,
          (-1 : ℝ) ^ s.card * μ.real (⋂ i ∈ s, bad i) =
        μ.real (Set.univ : Set (Fin m → ℝ)) +
          ∑ s ∈ ((Finset.univ : Finset (Fin m)).powerset.filter Finset.Nonempty),
            (-1 : ℝ) ^ s.card * μ.real (⋂ i ∈ s, bad i) := by
    -- Proof comment: split the powerset sum into the empty subset term and the nonempty
    -- remainder that appears in inclusion-exclusion.
    calc
      ∑ s ∈ (Finset.univ : Finset (Fin m)).powerset,
          (-1 : ℝ) ^ s.card * μ.real (⋂ i ∈ s, bad i) =
          ∑ s ∈ ((Finset.univ : Finset (Fin m)).powerset.filter Finset.Nonempty),
            (-1 : ℝ) ^ s.card * μ.real (⋂ i ∈ s, bad i) +
              ∑ s ∈ ((Finset.univ : Finset (Fin m)).powerset.filter fun s ↦ ¬ Finset.Nonempty s),
                (-1 : ℝ) ^ s.card * μ.real (⋂ i ∈ s, bad i) := by
            simpa using
              (Finset.sum_filter_add_sum_filter_not
                (s := (Finset.univ : Finset (Fin m)).powerset)
                (p := Finset.Nonempty)
                (f := fun s ↦ (-1 : ℝ) ^ s.card * μ.real (⋂ i ∈ s, bad i))).symm
      _ = μ.real (Set.univ : Set (Fin m → ℝ)) +
            ∑ s ∈ ((Finset.univ : Finset (Fin m)).powerset.filter Finset.Nonempty),
              (-1 : ℝ) ^ s.card * μ.real (⋂ i ∈ s, bad i) := by
            rw [add_comm]
            have hempty :
                ∑ s ∈ ((Finset.univ : Finset (Fin m)).powerset.filter fun s ↦ ¬ Finset.Nonempty s),
                    (-1 : ℝ) ^ s.card * μ.real (⋂ i ∈ s, bad i) =
                  μ.real (Set.univ : Set (Fin m → ℝ)) := by
              rw [show
                  ((Finset.univ : Finset (Fin m)).powerset.filter fun s ↦ ¬ Finset.Nonempty s) =
                    ({∅} : Finset (Finset (Fin m))) by
                  ext s
                  simp]
              simp
            rw [hempty]
  have hnegNonemptySum :
      -∑ s ∈ ((Finset.univ : Finset (Fin m)).powerset.filter Finset.Nonempty),
          (-1 : ℝ) ^ (s.card + 1) * μ.real (⋂ i ∈ s, bad i) =
        ∑ s ∈ ((Finset.univ : Finset (Fin m)).powerset.filter Finset.Nonempty),
          (-1 : ℝ) ^ s.card * μ.real (⋂ i ∈ s, bad i) := by
    -- Proof comment: negating the inclusion-exclusion sum removes exactly one factor of `-1`.
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro s hs
    calc
      -(((-1 : ℝ) ^ (s.card + 1)) * μ.real (⋂ i ∈ s, bad i)) =
          -((((-1 : ℝ) ^ s.card) * (-1)) * μ.real (⋂ i ∈ s, bad i)) := by
            rw [pow_succ]
      _ = (-1 : ℝ) ^ s.card * μ.real (⋂ i ∈ s, bad i) := by
            ring
  have hGoodMeas :
      MeasurableSet
        ((Set.univ : Set (Fin m → ℝ)) \
          ⋃ i ∈ (Finset.univ : Finset (Fin m)), bad i) := by
    -- Proof comment: the good-coordinate region is the complement of a finite measurable union.
    exact MeasurableSet.univ.diff hUnionMeas
  have hprefixCubeEq :
      ({z : Fin m → ℝ | ∑ i, z i ≤ (t : ℝ)} ∩ Set.Icc (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1)) =
        simplex ∩ Set.Icc (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1) := by
    -- Proof comment: on the cube, the lower-coordinate bounds already present in `Icc` produce
    -- the positive-simplex spelling.
    ext z
    constructor
    · intro hz
      rcases hz with ⟨hz_sum, hz_cube⟩
      exact ⟨⟨fun i ↦ hz_cube.1 i, hz_sum⟩, hz_cube⟩
    · intro hz
      exact ⟨hz.1.2, hz.2⟩
  calc
    (Measure.pi (fun _ : Fin m ↦ volume.restrict (Set.Icc (0 : ℝ) 1))).real
        {z : Fin m → ℝ | ∑ i, z i ≤ (t : ℝ)} =
        volume.real (simplex ∩ Set.Icc (fun _ ↦ (0 : ℝ)) (fun _ ↦ 1)) := by
          rw [unitIntervalPi_eq_volumeRestrictCube m, measureReal_def]
          rw [Measure.restrict_apply hprefixMeas, measureReal_def]
          -- Proof comment: intersecting the sum sublevel with the cube is exactly the same as
          -- intersecting the positive simplex with the cube.
          exact congrArg ENNReal.toReal
            (congrArg (fun s : Set (Fin m → ℝ) => (volume : Measure (Fin m → ℝ)) s) hprefixCubeEq)
    _ = volume.real (simplex ∩ Set.univ.pi (fun _ : Fin m ↦ Set.Iio (1 : ℝ))) := by
          -- Proof comment: switch from the closed to the open upper cube, which is the spelling
          -- matched by the bad-coordinate complement.
          exact positiveSimplexClosedUpperCube_real m (t : ℝ)
    _ = volume.real
          (simplex ∩
            ((Set.univ : Set (Fin m → ℝ)) \
              ⋃ i ∈ (Finset.univ : Finset (Fin m)), bad i)) := by
          rw [unitCubeOpen_eq_diff_badCoords]
    _ = μ.real
          ((Set.univ : Set (Fin m → ℝ)) \
            ⋃ i ∈ (Finset.univ : Finset (Fin m)), bad i) := by
          -- Proof comment: move the simplex intersection into the measure by passing to the
          -- restricted simplex measure exactly once.
          simpa [μ, Set.inter_assoc, Set.inter_left_comm, Set.inter_comm] using
            (measureReal_restrict_apply
              (μ := (volume : Measure (Fin m → ℝ)))
              (s := simplex)
              (t := (Set.univ : Set (Fin m → ℝ)) \
                ⋃ i ∈ (Finset.univ : Finset (Fin m)), bad i)
              hGoodMeas).symm
    _ = μ.real (Set.univ : Set (Fin m → ℝ)) -
          μ.real (⋃ i ∈ (Finset.univ : Finset (Fin m)), bad i) := by
          -- Proof comment: under the restricted simplex measure, the good region is the
          -- complement of the bad-coordinate union.
          simpa using
            (measureReal_sdiff
              (μ := μ)
              (s₁ := (Set.univ : Set (Fin m → ℝ)))
              (s₂ := ⋃ i ∈ (Finset.univ : Finset (Fin m)), bad i)
              (by intro x hx; simp)
              hUnionMeas hμFinite)
    _ = μ.real (Set.univ : Set (Fin m → ℝ)) -
          ∑ s ∈ ((Finset.univ : Finset (Fin m)).powerset.filter Finset.Nonempty),
            (-1 : ℝ) ^ (s.card + 1) * μ.real (⋂ i ∈ s, bad i) := by
          -- Proof comment: inclusion-exclusion expands the bad-coordinate union into powerset
          -- intersections.
          rw [MeasureTheory.measureReal_biUnion_eq_sum_powerset
            (μ := μ)
            (t := (Finset.univ : Finset (Fin m)))
            (s := bad)
            (hs := fun i _ ↦ hbadMeas i)
            (fun _ _ ↦ measure_ne_top_of_subset (Set.subset_univ _) hμFinite)]
    _ = μ.real (Set.univ : Set (Fin m → ℝ)) +
          ∑ s ∈ ((Finset.univ : Finset (Fin m)).powerset.filter Finset.Nonempty),
            (-1 : ℝ) ^ s.card * μ.real (⋂ i ∈ s, bad i) := by
          rw [sub_eq_add_neg, hnegNonemptySum]
    _ =
        ∑ s ∈ (Finset.univ : Finset (Fin m)).powerset,
          (-1 : ℝ) ^ s.card * μ.real (⋂ i ∈ s, bad i) := by
          -- Proof comment: reincorporate the empty-subset term, which is exactly `μ.real univ`.
          rw [hpowSplit]
    _ =
        ∑ s ∈ (Finset.univ : Finset (Fin m)).powerset,
          (-1 : ℝ) ^ s.card *
            volume.real {z : Fin m → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ (t : ℝ) - s.card} := by
          -- Proof comment: each powerset intersection is a translated simplex, so it depends only
          -- on the subset cardinality.
          refine Finset.sum_congr rfl ?_
          intro s hs
          congr 1
          have hinterMeas : MeasurableSet (⋂ i ∈ s, bad i) :=
            s.measurableSet_biInter fun i hi ↦ hbadMeas i
          calc
            μ.real (⋂ i ∈ s, bad i) =
                volume.real ((⋂ i ∈ s, bad i) ∩ simplex) := by
                  simpa [μ, Set.inter_comm] using
                    (measureReal_restrict_apply
                      (μ := (volume : Measure (Fin m → ℝ)))
                      (s := simplex)
                      (t := ⋂ i ∈ s, bad i)
                      hinterMeas)
            _ =
                volume.real (simplex ∩ ⋂ i ∈ s, bad i) := by
                  rw [Set.inter_comm]
            _ =
                volume.real
                  {z : Fin m → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ (t : ℝ) - s.card} := by
                  simpa [simplex] using positiveSimplexShift_real m s (t : ℝ)
    _ =
        ∑ k ∈ Finset.range (m + 1),
          (Nat.choose m k : ℝ) *
            (((-1 : ℝ) ^ k) *
              volume.real {z : Fin m → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ (t : ℝ) - k}) := by
          -- Proof comment: regroup the powerset contributions by subset cardinality.
          simpa [Finset.card_univ, nsmul_eq_mul] using
            (Finset.sum_powerset_apply_card
              (f := fun k : ℕ ↦
                (-1 : ℝ) ^ k *
                  volume.real
                    {z : Fin m → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ (t : ℝ) - k})
              (x := (Finset.univ : Finset (Fin m))))
    _ =
        ∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) *
            volume.real {z : Fin m → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ (t : ℝ) - k} := by
          -- Proof comment: rewrite the grouped cardinality sum into the target coefficient order.
          refine Finset.sum_congr rfl ?_
          intro k hk
          ring

/-- Each shifted positive-simplex term in the inclusion-exclusion sum
is either the polynomial simplex volume for a nonnegative threshold or `0` once the threshold is
negative. -/
private theorem shiftedPositiveSimplexReal_eq_if
    (m : ℕ) (t : NNReal) (k : ℕ) :
    volume.real {z : Fin m → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ (t : ℝ) - k} =
      if k ≤ Nat.floor (t : ℝ) then
        ((t : ℝ) - k) ^ m / (Nat.factorial m : ℝ)
      else 0 := by
  by_cases hk : k ≤ Nat.floor (t : ℝ)
  · -- Proof comment: below the floor cutoff, the shifted threshold stays nonnegative and the
    -- simplex-volume formula applies directly.
    have hnonneg : 0 ≤ (t : ℝ) - k := by
      have hk_real : (k : ℝ) ≤ (t : ℝ) := (Nat.le_floor_iff t.2).1 hk
      linarith
    simp [hk, volumeReal_positiveSimplex_eq_pow_div_factorial m ((t : ℝ) - k) hnonneg]
  · -- Proof comment: above the floor cutoff, the shifted threshold is negative, so the simplex is
    -- empty and its real volume vanishes.
    have hfloor_lt : Nat.floor (t : ℝ) < k := lt_of_not_ge hk
    have hneg : (t : ℝ) - k < 0 := by
      have hk_real : (t : ℝ) < (k : ℝ) := (Nat.floor_lt t.2).1 hfloor_lt
      linarith
    simp [hk, volumeReal_positiveSimplex_eq_zero_of_neg m ((t : ℝ) - k) hneg]

/-- After rewriting the shifted simplex volumes with the floor cutoff,
the alternating inclusion-exclusion sum truncates exactly to `range (⌊t⌋ + 1)`. -/
private theorem cutoffAlternatingSimplexSum_eq_floorRange
    (m : ℕ) (t : NNReal) :
    ∑ k ∈ Finset.range (m + 1),
      (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) *
        (if k ≤ Nat.floor (t : ℝ) then
          ((t : ℝ) - k) ^ m / (Nat.factorial m : ℝ)
        else 0) =
      ∑ k ∈ Finset.range (Nat.floor (t : ℝ) + 1),
        (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * ((t : ℝ) - k) ^ m /
          (Nat.factorial m : ℝ) := by
  by_cases hfloor_le : Nat.floor (t : ℝ) ≤ m
  · -- Proof comment: when `⌊t⌋ ≤ m`, only the initial `⌊t⌋ + 1` terms survive; every later term
    -- in `range (m + 1)` is killed by the cutoff `if`.
    have hsubset :
        Finset.range (Nat.floor (t : ℝ) + 1) ⊆ Finset.range (m + 1) := by
      intro k hk
      exact Finset.mem_range.2 <|
        lt_of_lt_of_le (Finset.mem_range.1 hk) (Nat.succ_le_succ hfloor_le)
    calc
      ∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) *
            (if k ≤ Nat.floor (t : ℝ) then
              ((t : ℝ) - k) ^ m / (Nat.factorial m : ℝ)
            else 0) =
          ∑ k ∈ Finset.range (Nat.floor (t : ℝ) + 1),
            (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) *
              (if k ≤ Nat.floor (t : ℝ) then
                ((t : ℝ) - k) ^ m / (Nat.factorial m : ℝ)
              else 0) := by
                symm
                refine Finset.sum_subset hsubset ?_
                intro k hkbig hksmall
                have hfloor_lt_k : Nat.floor (t : ℝ) < k := by
                  exact Nat.lt_of_succ_le (Nat.not_lt.1 (by simpa using hksmall))
                simp [ite_eq_right (Nat.not_le_of_lt hfloor_lt_k)]
      _ =
          ∑ k ∈ Finset.range (Nat.floor (t : ℝ) + 1),
            (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * ((t : ℝ) - k) ^ m /
              (Nat.factorial m : ℝ) := by
                refine Finset.sum_congr rfl ?_
                intro k hk
                have hk_le : k ≤ Nat.floor (t : ℝ) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
                have hmul :
                    (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) *
                        (((t : ℝ) - k) ^ m / (Nat.factorial m : ℝ)) =
                      (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * ((t : ℝ) - k) ^ m /
                        (Nat.factorial m : ℝ) := by
                  ring
                simpa [hk_le] using hmul
  · -- Proof comment: when `m < ⌊t⌋`, every term in `range (m + 1)` survives, and the longer
    -- target range contributes only the vanishing tail where `Nat.choose m k = 0`.
    have hm_lt_floor : m < Nat.floor (t : ℝ) := lt_of_not_ge hfloor_le
    have hsubset :
        Finset.range (m + 1) ⊆ Finset.range (Nat.floor (t : ℝ) + 1) := by
      intro k hk
      exact Finset.mem_range.2 <|
        lt_of_lt_of_le (Finset.mem_range.1 hk) (Nat.succ_le_succ (Nat.le_of_lt hm_lt_floor))
    calc
      ∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) *
            (if k ≤ Nat.floor (t : ℝ) then
              ((t : ℝ) - k) ^ m / (Nat.factorial m : ℝ)
            else 0) =
      ∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * ((t : ℝ) - k) ^ m /
              (Nat.factorial m : ℝ) := by
                refine Finset.sum_congr rfl ?_
                intro k hk
                have hk_le_m : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
                have hk_le_floor : k ≤ Nat.floor (t : ℝ) :=
                  le_trans hk_le_m (Nat.le_of_lt hm_lt_floor)
                have hmul :
                    (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) *
                        (((t : ℝ) - k) ^ m / (Nat.factorial m : ℝ)) =
                      (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * ((t : ℝ) - k) ^ m /
                        (Nat.factorial m : ℝ) := by
                  ring
                simpa [hk_le_floor] using hmul
      _ =
          ∑ k ∈ Finset.range (Nat.floor (t : ℝ) + 1),
            (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * ((t : ℝ) - k) ^ m /
              (Nat.factorial m : ℝ) := by
                refine Finset.sum_subset hsubset ?_
                intro k hkbig hksmall
                have hm_lt_k : m < k := by
                  exact Nat.lt_of_succ_le (Nat.not_lt.1 (by simpa using hksmall))
                simp [Nat.choose_eq_zero_of_lt hm_lt_k]

/-- The deterministic Irwin--Hall sublevel formula for the sum of `m`
independent `Uniform[0,1]` coordinates. -/
theorem measureReal_sum_le_uniformUnit (m : ℕ) (t : NNReal) :
    (Measure.pi (fun _ : Fin m ↦ volume.restrict (Set.Icc (0 : ℝ) 1))).real {z | ∑ i, z i ≤ (t : ℝ)} =
      ∑ k ∈ Finset.range (Nat.floor (t : ℝ) + 1),
        (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * ((t : ℝ) - k) ^ m /
          (Nat.factorial m : ℝ) := by
  -- Route correction: the product law is now normalized to ambient cube volume before the
  -- inclusion-exclusion step, so the only remaining work is the deterministic simplex-volume
  -- computation in that normal form.
  calc
    (Measure.pi (fun _ : Fin m ↦ volume.restrict (Set.Icc (0 : ℝ) 1))).real
        {z : Fin m → ℝ | ∑ i, z i ≤ (t : ℝ)} =
        ∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) *
            volume.real {z : Fin m → ℝ | (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ (t : ℝ) - k} := by
              rw [unitIntervalPrefixSumSublevel_real_as_simplexMeasureSum m t]
    _ =
        ∑ k ∈ Finset.range (m + 1),
          (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) *
            (if k ≤ Nat.floor (t : ℝ) then
              ((t : ℝ) - k) ^ m / (Nat.factorial m : ℝ)
            else 0) := by
              -- Proof comment: rewrite each simplex summand using the positive-threshold closed
              -- form below the floor cutoff and the empty-simplex vanishing above it.
              refine Finset.sum_congr rfl ?_
              intro k hk
              rw [shiftedPositiveSimplexReal_eq_if m t k]
    _ =
        ∑ k ∈ Finset.range (Nat.floor (t : ℝ) + 1),
          (-1 : ℝ) ^ k * (Nat.choose m k : ℝ) * ((t : ℝ) - k) ^ m /
            (Nat.factorial m : ℝ) := cutoffAlternatingSimplexSum_eq_floorRange m t

end ProbabilityTheory
