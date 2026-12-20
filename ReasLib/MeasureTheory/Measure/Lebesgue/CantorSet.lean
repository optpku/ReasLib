/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
# Lebesgue measure of Cantor sets

The middle-thirds Cantor set has Lebesgue measure zero, since its
stage-`n` approximants have measure at most `(2 / 3)^n`.

The module also constructs a closed subset of the unit interval by
retaining the two outer quarters at every stage. Base-four expansions
with digits only zero and three give points in this set. Its approximants
have measure at most `(1 / 2)^n`, so the resulting set is null.
-/

set_option backward.isDefEq.respectTransparency false

public section

open MeasureTheory Set
open scoped Pointwise

namespace Real

/-- Dividing a set of reals by `3` is the same as scaling it by
`(1 / 3 : ℝ)`. -/
private lemma image_div_three_eq_smul (s : Set ℝ) :
    (· / 3) '' s = ((1 / 3 : ℝ) • s) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, by simp [div_eq_mul_inv, smul_eq_mul, mul_comm]⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, by simp [div_eq_mul_inv, smul_eq_mul, mul_comm]⟩

/-- Translating a set of reals preserves Lebesgue measure. -/
private lemma volume_image_add_const (c : ℝ) (s : Set ℝ) :
    volume ((fun x : ℝ ↦ x + c) '' s) = volume s := by
  -- The translation map is bijective and preserves volume.
  calc
    volume ((fun x : ℝ ↦ x + c) '' s) =
        volume ((fun x : ℝ ↦ x + c) ⁻¹' ((fun x : ℝ ↦ x + c) '' s)) := by
          symm
          exact measure_preimage_add_right volume c ((fun x : ℝ ↦ x + c) '' s)
    _ = volume s := by
      simp

/-- The `n`-th pre-Cantor set has measure at most `(2 / 3)^n`. -/
theorem volume_preCantorSet_le (n : ℕ) :
    volume (preCantorSet n) ≤ ENNReal.ofReal ((2 / 3 : ℝ) ^ n) := by
  induction n with
  | zero =>
      -- The zeroth pre-Cantor set is the unit interval.
      simp [preCantorSet_zero, Real.volume_Icc]
  | succ n ihn =>
      have hthird_nonneg : 0 ≤ (1 / 3 : ℝ) := by positivity
      have hscale :
          volume ((· / 3) '' preCantorSet n) =
            ENNReal.ofReal (1 / 3 : ℝ) * volume (preCantorSet n) := by
        -- Scaling by `1 / 3` rescales volume by the same factor in dimension one.
        rw [image_div_three_eq_smul, volume.addHaar_smul_of_nonneg hthird_nonneg]
        simp
      have hshift :
          volume ((fun x : ℝ ↦ x + 2 / 3) '' ((· / 3) '' preCantorSet n)) =
            volume ((· / 3) '' preCantorSet n) :=
        volume_image_add_const (2 / 3 : ℝ) ((· / 3) '' preCantorSet n)
      have hsucc_le :
          volume (preCantorSet (n + 1)) ≤ ENNReal.ofReal (2 / 3 : ℝ) * volume (preCantorSet n) := by
        -- The next-stage set is the union of two translated `1/3`-scaled copies.
        rw [preCantorSet_succ]
        have hunion :
            volume (((· / 3) '' preCantorSet n) ∪ ((fun x : ℝ ↦ (2 + x) / 3) '' preCantorSet n)) ≤
              volume ((· / 3) '' preCantorSet n) +
                volume (((fun x : ℝ ↦ (2 + x) / 3) '' preCantorSet n) : Set ℝ) := by
          exact measure_union_le ((· / 3) '' preCantorSet n)
            (((fun x : ℝ ↦ (2 + x) / 3) '' preCantorSet n) : Set ℝ)
        refine hunion.trans ?_
        exact le_of_eq <| by
          have htranslate :
              ((fun x ↦ (2 + x) / 3) '' preCantorSet n) =
                (fun x : ℝ ↦ x + 2 / 3) '' ((· / 3) '' preCantorSet n) := by
            ext x
            constructor
            · rintro ⟨y, hy, rfl⟩
              exact ⟨y / 3, ⟨y, hy, by ring_nf⟩, by ring_nf⟩
            · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
              exact ⟨z, hz, by ring_nf⟩
          calc
            volume ((· / 3) '' preCantorSet n) +
                volume (((fun x ↦ (2 + x) / 3) '' preCantorSet n)) =
                volume ((· / 3) '' preCantorSet n) +
                  volume ((fun x : ℝ ↦ x + 2 / 3) '' ((· / 3) '' preCantorSet n)) := by
                    rw [htranslate]
            _ = volume ((· / 3) '' preCantorSet n) + volume ((· / 3) '' preCantorSet n) := by
              rw [hshift]
            _ = ENNReal.ofReal (2 / 3 : ℝ) * volume (preCantorSet n) := by
              rw [hscale]
              calc
                ENNReal.ofReal (1 / 3 : ℝ) * volume (preCantorSet n) +
                    ENNReal.ofReal (1 / 3 : ℝ) * volume (preCantorSet n) =
                    (ENNReal.ofReal (1 / 3 : ℝ) + ENNReal.ofReal (1 / 3 : ℝ)) *
                      volume (preCantorSet n) := by
                        rw [add_mul]
                _ = ENNReal.ofReal (2 / 3 : ℝ) * volume (preCantorSet n) := by
                  have hconst :
                      ENNReal.ofReal (1 / 3 : ℝ) + ENNReal.ofReal (1 / 3 : ℝ) =
                        ENNReal.ofReal (2 / 3 : ℝ) := by
                    rw [← ENNReal.ofReal_add]
                    · norm_num
                    · positivity
                    · positivity
                  rw [hconst]
      calc
        volume (preCantorSet (n + 1)) ≤ ENNReal.ofReal (2 / 3 : ℝ) * volume (preCantorSet n) :=
          hsucc_le
        _ ≤ ENNReal.ofReal (2 / 3 : ℝ) * ENNReal.ofReal ((2 / 3 : ℝ) ^ n) := by
          gcongr
        _ = ENNReal.ofReal ((2 / 3 : ℝ) ^ (n + 1)) := by
          simpa [pow_succ, mul_comm, mul_left_comm, mul_assoc] using
            (ENNReal.ofReal_mul (p := (2 / 3 : ℝ)) (q := ((2 / 3 : ℝ) ^ n))
              (show 0 ≤ (2 / 3 : ℝ) by positivity)).symm

/-- The Cantor set has Lebesgue measure zero. -/
theorem volume_cantorSet : volume cantorSet = 0 := by
  -- Every pre-Cantor approximation bounds the Cantor set, and these bounds tend to zero.
  by_contra hCantor
  have hCantor_ne_top : volume cantorSet ≠ ⊤ := by
    have hInterval : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by
      exact (measure_Icc_lt_top (μ := volume) (a := (0 : ℝ)) (b := (1 : ℝ))).ne
    exact ne_top_of_le_ne_top hInterval (measure_mono cantorSet_subset_unitInterval)
  have hCantor_pos_toReal : 0 < (volume cantorSet).toReal :=
    ENNReal.toReal_pos hCantor hCantor_ne_top
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hCantor_pos_toReal (by norm_num : (2 / 3 : ℝ) < 1)
  have hsubset_bound : volume cantorSet ≤ ENNReal.ofReal ((2 / 3 : ℝ) ^ n) := by
    exact (measure_mono (by
      intro x hx
      exact Set.mem_iInter.mp hx n)).trans (volume_preCantorSet_le n)
  have htoReal_bound :
      (volume cantorSet).toReal ≤ ((2 / 3 : ℝ) ^ n) := by
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hsubset_bound
  exact not_lt_of_ge htoReal_bound hn

/-- The base-four pre-Cantor approximants keeping only the leftmost and
rightmost quarters at each stage. -/
@[expose] def quarterPreCantorSet : ℕ → Set ℝ
  | 0 => Set.Icc 0 1
  | n + 1 => (· / 4) '' quarterPreCantorSet n ∪ (fun x ↦ (3 + x) / 4) '' quarterPreCantorSet n

/-- The zeroth outer-quarter stage is the full unit interval. -/
@[simp] theorem quarterPreCantorSet_zero : quarterPreCantorSet 0 = Set.Icc 0 1 := rfl

/-- The next outer-quarter stage is the union of the two scaled copies of the previous stage. -/
theorem quarterPreCantorSet_succ (n : ℕ) :
    quarterPreCantorSet (n + 1) =
      (· / 4) '' quarterPreCantorSet n ∪ (fun x ↦ (3 + x) / 4) '' quarterPreCantorSet n := rfl

/-- The base-four Cantor-type set whose digits are only `0` or `3`. -/
@[expose] def quarterCantorSet : Set ℝ :=
  ⋂ n, quarterPreCantorSet n

/-- Any base-four expansion using only digits `0` and `3` belongs to
the base-four Cantor set. -/
theorem ofDigits_mem_quarterCantorSet {a : ℕ → Fin 4}
    (h : ∀ n, a n = 0 ∨ a n = 3) : Real.ofDigits a ∈ quarterCantorSet := by
  -- Proof comment: at each stage, the first digit decides whether the point lies in the left or
  -- right quarter, and the tail remains a valid `0/3` expansion.
  simp only [quarterCantorSet, Set.mem_iInter]
  intro i
  induction i generalizing a with
  | zero =>
      simp only [quarterPreCantorSet, Set.mem_Icc]
      exact ⟨Real.ofDigits_nonneg a, Real.ofDigits_le_one a⟩
  | succ i ih =>
      simp only [quarterPreCantorSet, Set.mem_union, Set.mem_image, ← exists_or]
      let tail : ℝ := Real.ofDigits (fun n ↦ a (n + 1))
      have htail : tail ∈ quarterPreCantorSet i := by
        exact ih (fun n ↦ h (n + 1))
      have hsplit :
          Real.ofDigits a = (a 0 : ℝ) / 4 + tail / 4 := by
        -- Proof comment: split the base-four series into its first digit and the shifted tail.
        rw [Real.ofDigits_eq_sum_add_ofDigits a 1]
        simp [tail, Real.ofDigitsTerm]
        ring
      rcases h 0 with h0 | h0
      · refine ⟨tail, ?_⟩
        left
        refine ⟨htail, ?_⟩
        rw [hsplit, h0]
        norm_num
      · refine ⟨tail, ?_⟩
        right
        refine ⟨htail, ?_⟩
        rw [hsplit, h0]
        have hthree : (((3 : Fin 4) : ℝ)) = 3 := by
          norm_num
        rw [hthree]
        ring

/-- Each successive base-four pre-Cantor stage is contained in the
previous one. -/
private theorem quarterPreCantorSet_succ_subset (n : ℕ) :
    quarterPreCantorSet (n + 1) ⊆ quarterPreCantorSet n := by
  -- Proof comment: either quarter map lands back in the previous stage, and the base case lands
  -- in `[0,1]` by elementary interval arithmetic.
  intro x hx
  induction n generalizing x with
  | zero =>
      rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · rcases hy with ⟨hy0, hy1⟩
        constructor <;> nlinarith
      · rcases hy with ⟨hy0, hy1⟩
        constructor <;> nlinarith
  | succ n ih =>
      rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · exact Or.inl ⟨y, ih hy, rfl⟩
      · exact Or.inr ⟨y, ih hy, rfl⟩

/-- The base-four pre-Cantor approximants form a decreasing sequence of
sets. -/
theorem quarterPreCantorSet_antitone : Antitone quarterPreCantorSet := by
  -- Proof comment: the stagewise subset relation upgrades to antitonicity along `ℕ`.
  exact antitone_nat_of_succ_le quarterPreCantorSet_succ_subset

/-- The base-four Cantor set sits inside the unit interval. -/
theorem quarterCantorSet_subset_unitInterval :
    quarterCantorSet ⊆ Set.Icc (0 : ℝ) 1 := by
  -- Proof comment: the intersection is contained in its zeroth approximant `[0,1]`.
  exact Set.iInter_subset _ 0

/-- Every base-four pre-Cantor stage is closed. -/
private theorem isClosed_quarterPreCantorSet (n : ℕ) :
    IsClosed (quarterPreCantorSet n) := by
  let f := Homeomorph.mulRight₀ (1 / 4 : ℝ) (by norm_num)
  let g := (Homeomorph.addRight (3 : ℝ)).trans f
  -- Proof comment: each stage is obtained from the previous one by two closed embeddings and a
  -- finite union.
  induction n with
  | zero =>
      simpa [quarterPreCantorSet] using isClosed_Icc
  | succ n ih =>
      refine IsClosed.union ?_ ?_
      · simpa [f, div_eq_mul_inv] using
          f.isClosedEmbedding.isClosed_iff_image_isClosed.mp ih
      · simpa [g, f, div_eq_mul_inv, add_comm, add_left_comm, add_assoc] using
          g.isClosedEmbedding.isClosed_iff_image_isClosed.mp ih

/-- The base-four Cantor set is closed. -/
theorem isClosed_quarterCantorSet :
    IsClosed quarterCantorSet := by
  -- Proof comment: closedness is preserved under countable intersections of the closed stages.
  simpa [quarterCantorSet] using isClosed_iInter isClosed_quarterPreCantorSet

/-- The map `x ↦ x / 4` shrinks Lebesgue measure by a factor `1 / 4`
on images. -/
private theorem volume_image_div_four (s : Set ℝ) :
    volume ((fun x : ℝ ↦ x / 4) '' s) = ENNReal.ofReal (1 / 4 : ℝ) * volume s := by
  have himage : (fun x : ℝ ↦ x / 4) '' s = (1 / 4 : ℝ) • s := by
    change (fun x : ℝ ↦ x / 4) '' s = (fun x : ℝ ↦ (1 / 4 : ℝ) * x) '' s
    congr 1
    funext x
    ring
  rw [himage, volume.addHaar_smul_of_nonneg (by positivity : 0 ≤ (1 / 4 : ℝ))]
  simp

/-- The affine branch `x ↦ (3 + x) / 4` also shrinks Lebesgue measure
by a factor `1 / 4` on images. -/
private theorem volume_image_addThree_div_four (s : Set ℝ) :
    volume ((fun x : ℝ ↦ (3 + x) / 4) '' s) = ENNReal.ofReal (1 / 4 : ℝ) * volume s := by
  have himage :
      (fun x : ℝ ↦ (3 + x) / 4) '' s =
        (fun x : ℝ ↦ x / 4) '' ((fun x : ℝ ↦ x + 3) '' s) := by
    -- Proof comment: factor the affine branch as translation by `3` followed by division by `4`.
    simpa [Function.comp, add_comm, add_left_comm, add_assoc, div_eq_mul_inv, mul_add, add_mul,
      mul_comm, mul_left_comm, mul_assoc] using
      (Set.image_image (fun x : ℝ ↦ x / 4) (fun x : ℝ ↦ x + 3) s).symm
  -- Proof comment: combine the translation invariance with the quarter-scaling lemma.
  rw [himage, volume_image_div_four, volume_image_add_const]

/-- The stagewise base-four approximants have exponentially decaying
Lebesgue measure. -/
theorem volume_quarterPreCantorSet_le (n : ℕ) :
    volume (quarterPreCantorSet n) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
  induction n with
  | zero =>
      -- Proof comment: the initial stage is the whole unit interval and has measure `1`.
      simp [Real.volume_Icc]
  | succ n ih =>
      -- Proof comment: each stage is a union of two quarter-sized affine images of the previous
      -- stage, so its measure is at most half of the previous measure.
      calc
        volume (quarterPreCantorSet (n + 1))
            ≤ volume ((fun x : ℝ ↦ x / 4) '' quarterPreCantorSet n) +
                volume ((fun x : ℝ ↦ (3 + x) / 4) '' quarterPreCantorSet n) := by
                  simpa [quarterPreCantorSet] using
                    measure_union_le ((fun x : ℝ ↦ x / 4) '' quarterPreCantorSet n)
                      ((fun x : ℝ ↦ (3 + x) / 4) '' quarterPreCantorSet n)
        _ = ENNReal.ofReal (1 / 4 : ℝ) * volume (quarterPreCantorSet n) +
              ENNReal.ofReal (1 / 4 : ℝ) * volume (quarterPreCantorSet n) := by
                rw [volume_image_div_four, volume_image_addThree_div_four]
        _ = ENNReal.ofReal (1 / 2 : ℝ) * volume (quarterPreCantorSet n) := by
              rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
              norm_num
        _ ≤ ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
              gcongr
        _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := by
              simp [pow_succ, ENNReal.ofReal_mul, mul_comm]

/-- The base-four Cantor set has Lebesgue measure zero. -/
theorem volume_quarterCantorSet : volume quarterCantorSet = 0 := by
  -- Every pre-Cantor approximation bounds the Cantor set, and these bounds tend to zero.
  by_contra hCantor
  have hCantor_ne_top : volume quarterCantorSet ≠ ⊤ := by
    have hInterval : volume (Set.Icc (0 : ℝ) 1) ≠ ⊤ := by
      exact (measure_Icc_lt_top (μ := volume) (a := (0 : ℝ)) (b := (1 : ℝ))).ne
    exact ne_top_of_le_ne_top hInterval (measure_mono quarterCantorSet_subset_unitInterval)
  have hCantor_pos_toReal : 0 < (volume quarterCantorSet).toReal :=
    ENNReal.toReal_pos hCantor hCantor_ne_top
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hCantor_pos_toReal (by norm_num : (1 / 2 : ℝ) < 1)
  have hsubset_bound : volume quarterCantorSet ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
    exact (measure_mono (by
      intro x hx
      exact Set.mem_iInter.mp hx n)).trans (volume_quarterPreCantorSet_le n)
  have htoReal_bound :
      (volume quarterCantorSet).toReal ≤ ((1 / 2 : ℝ) ^ n) := by
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hsubset_bound
  exact not_lt_of_ge htoReal_bound hn

end Real
