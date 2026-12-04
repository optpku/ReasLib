/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

module

public import ReasLib.Optimization.IntegerProgramming.LiftedFlowCover
public import ReasLib.Optimization.IntegerProgramming.OneStepFlow
public import ReasLib.Optimization.IntegerProgramming.OrderedFlowCoverLifting
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lifting coefficients for ordered flow covers

For a flow cover ordered by descending capacity, an outside coefficient pair
gives an affine minorant of the lifting profile with two distinct contacts
precisely when it satisfies the corresponding one-step criterion. For a
positive outside capacity at most the budget, the module classifies these
pairs into four admissible families by examining breakpoints and gaps
of the profile.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 7.3.
-/

public section

open scoped BigOperators

namespace OrderedFlowCover

variable {n : ℕ}

/-- The ordered lifting profile is nonnegative at zero under the ordered cut hypotheses. -/
private theorem liftingFunction_zero_nonneg
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r : ℕ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r) :
    0 ≤
      flow_cover_lifting_function
        b
        (flow_cover_excess a b C)
        (a ∘ coverOrder)
        0 := by
  -- Reuse the normalized value at the origin instead of reopening the interval decomposition.
  simp [liftingFunction_zero a b C coverOrder r ha_nonneg hC hcoverOrder hordered hr]

/-- The ordered outside-coordinate criterion requires the affine line `u ↦ αᵢ u + βᵢ` to lie below
the common lifting function on `[0, a i]` and to meet it at two distinct points of that interval. -/
@[expose] def outsideCriterion
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (i : Fin n)
    (αᵢ βᵢ : ℝ) : Prop :=
  let f := flow_cover_lifting_function b (flow_cover_excess a b C) (a ∘ coverOrder)
  (∀ y ∈ Set.Icc (0 : ℝ) (a i), αᵢ * y + βᵢ ≤ f y) ∧
    ∃ y' ∈ Set.Icc (0 : ℝ) (a i),
      ∃ y'' ∈ Set.Icc (0 : ℝ) (a i),
        y' ≠ y'' ∧
          αᵢ * y' + βᵢ = f y' ∧
            αᵢ * y'' + βᵢ = f y''

/-- The zero affine pair has two distinct contacts with the ordered lifting profile on every
positive effective interval. -/
theorem cappedCriterion_zero
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r : ℕ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    (i : Fin n)
    (hi_pos : 0 < a i) :
    OneStepLifting.cappedCriterion
      b
      (a i)
      (flow_cover_lifting_function b (flow_cover_excess a b C) (a ∘ coverOrder))
      0
      0 := by
  have hb_pos : 0 < b := by
    have hlt_sum : flow_cover_excess a b C < ∑ j ∈ C, a j :=
      excess_lt_cover_sum a b C coverOrder r ha_nonneg hcoverOrder hordered hr
    rw [flow_cover_excess_eq_sum_sub] at hlt_sum
    linarith
  have hcap_pos : 0 < min (a i) b := lt_min hi_pos hb_pos
  have hlt_first :
      flow_cover_excess a b C < weight C a coverOrder 1 :=
    excess_lt_first_weight a b C coverOrder r hordered hr
  have hpartial_first :
      partialSum C a coverOrder 1 = weight C a coverOrder 1 := by
    simp [partialSum]
  have hgap_pos :
      0 < partialSum C a coverOrder 1 - flow_cover_excess a b C := by
    linarith
  let y :=
    min
      (min (a i) b)
      (partialSum C a coverOrder 1 - flow_cover_excess a b C) / 2
  have hy_pos : 0 < y := by
    dsimp [y]
    have hmin_pos :
        0 < min
          (min (a i) b)
          (partialSum C a coverOrder 1 - flow_cover_excess a b C) :=
      lt_min hcap_pos hgap_pos
    linarith
  have hy_cap : y ≤ min (a i) b := by
    dsimp [y]
    have hmin_le :
        min
            (min (a i) b)
            (partialSum C a coverOrder 1 - flow_cover_excess a b C) ≤
          min (a i) b :=
      min_le_left _ _
    linarith [hmin_le, hcap_pos.le]
  have hy_gap :
      y < partialSum C a coverOrder 1 - flow_cover_excess a b C := by
    dsimp [y]
    have hmin_le :
        min
            (min (a i) b)
            (partialSum C a coverOrder 1 - flow_cover_excess a b C) ≤
          partialSum C a coverOrder 1 - flow_cover_excess a b C :=
      min_le_right _ _
    linarith
  have hyIcc : y ∈ Set.Icc (0 : ℝ) b :=
    ⟨hy_pos.le, hy_cap.trans (min_le_right _ _)⟩
  have hr_pos : 0 < r := Nat.lt_of_lt_of_le Nat.zero_lt_one hr.1
  have hyPiece :
      y ∈
        Set.Ico
          (partialSum C a coverOrder 0)
          (partialSum C a coverOrder (0 + 1) - flow_cover_excess a b C) := by
    simpa [partialSum] using And.intro hy_pos.le hy_gap
  have hyEval :
      flow_cover_lifting_function
          b
          (flow_cover_excess a b C)
          (a ∘ coverOrder)
          y = 0 := by
    simpa using
      flow_cover_lifting_function_eq_constant_on_cover_intervals
        a
        b
        C
        coverOrder
        r
        y
        ha_nonneg
        hC
        hcoverOrder
        hordered
        hr
        hyIcc
        hr_pos
        hyPiece
  refine ⟨?_, 0, ?_, y, ?_, ?_, ?_, ?_⟩
  · intro z hz
    -- Nonnegativity of the profile proves validity of the zero affine minorant.
    simpa using
      liftingFunction_nonneg
        a b C coverOrder r ha_nonneg hC hcoverOrder hordered hr
        ⟨hz.1, hz.2.trans (min_le_right _ _)⟩
  · exact ⟨le_rfl, hcap_pos.le⟩
  · exact ⟨hy_pos.le, hy_cap⟩
  · exact ne_of_lt hy_pos
  · simpa using
      (liftingFunction_zero a b C coverOrder r
        ha_nonneg hC hcoverOrder hordered hr).symm
  · simpa using hyEval.symm

/-- When the ordered profile is nonnegative at zero, the affine minorant and two-contact criterion
on `[0, a i]` is equivalent to validity and two distinct tight points on the one-step flow set. -/
theorem outsideCriterion_iff_oneStep
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (i : Fin n)
    (αᵢ βᵢ : ℝ)
    (hf_zero_nonneg :
      0 ≤
        flow_cover_lifting_function
          b
          (flow_cover_excess a b C)
          (a ∘ coverOrder)
          0) :
    outsideCriterion a b C coverOrder i αᵢ βᵢ ↔
      one_step_lifting_valid
        (a i)
        (flow_cover_lifting_function b (flow_cover_excess a b C) (a ∘ coverOrder))
        αᵢ
        βᵢ ∧
      ∃ y' y'',
        y' ≠ y'' ∧
          one_step_lifting_tight_point
            (a i)
            (flow_cover_lifting_function b (flow_cover_excess a b C) (a ∘ coverOrder))
            αᵢ
            βᵢ
            y' ∧
          one_step_lifting_tight_point
            (a i)
            (flow_cover_lifting_function b (flow_cover_excess a b C) (a ∘ coverOrder))
            αᵢ
            βᵢ
            y'' := by
  let f := flow_cover_lifting_function b (flow_cover_excess a b C) (a ∘ coverOrder)
  constructor
  · intro hcriterion
    -- Use the one-step interval laws to rewrite validity and tightness.
    dsimp [outsideCriterion, f] at hcriterion
    rcases hcriterion with ⟨hinterval, htight⟩
    refine ⟨?_, ?_⟩
    · rw [one_step_lifting_valid_iff_interval hf_zero_nonneg]
      · simpa [f] using hinterval
    · rw [one_step_lifting_two_distinct_tight_points_iff]
      simpa [f] using htight
  · rintro ⟨hvalid, htight⟩
    -- Recover interval validity and the two contacts from the one-step data.
    dsimp [outsideCriterion, f]
    refine ⟨?_, ?_⟩
    · rw [← one_step_lifting_valid_iff_interval hf_zero_nonneg]
      · simpa [f] using hvalid
    · rw [one_step_lifting_two_distinct_tight_points_iff] at htight
      simpa [f] using htight

/-- Under the ordered flow-cover cut hypotheses, the affine minorant and two-contact criterion on
`[0, a i]` is equivalent to one-step validity and two distinct tight points. -/
theorem outsideCriterion_iff_of_cutIndex
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r : ℕ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    (i : Fin n)
    (αᵢ βᵢ : ℝ) :
    outsideCriterion a b C coverOrder i αᵢ βᵢ ↔
      one_step_lifting_valid
        (a i)
        (flow_cover_lifting_function b (flow_cover_excess a b C) (a ∘ coverOrder))
        αᵢ
        βᵢ ∧
      ∃ y' y'',
        y' ≠ y'' ∧
          one_step_lifting_tight_point
            (a i)
            (flow_cover_lifting_function b (flow_cover_excess a b C) (a ∘ coverOrder))
            αᵢ
            βᵢ
            y' ∧
          one_step_lifting_tight_point
            (a i)
            (flow_cover_lifting_function b (flow_cover_excess a b C) (a ∘ coverOrder))
            αᵢ
            βᵢ
            y'' := by
  -- Reuse the zero-value normalization to discharge the nonnegativity side condition once.
  exact
    outsideCriterion_iff_oneStep
      a
      b
      C
      coverOrder
      i
      αᵢ
      βᵢ
      (liftingFunction_zero_nonneg
        a b C coverOrder r ha_nonneg hC hcoverOrder hordered hr)

/-- If `a i ≤ b`, the capped and uncapped affine minorant and two-contact criteria agree for the
ordered lifting profile. -/
theorem cappedCriterion_iff_outside_of_le
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (i : Fin n)
    (αᵢ βᵢ : ℝ)
    (hi_le_b : a i ≤ b) :
    OneStepLifting.cappedCriterion
        b
        (a i)
        (flow_cover_lifting_function b (flow_cover_excess a b C) (a ∘ coverOrder))
        αᵢ
        βᵢ ↔
      outsideCriterion a b C coverOrder i αᵢ βᵢ := by
  -- The capacity bound makes the effective capacity equal to `a i`.
  simp only [OneStepLifting.cappedCriterion, outsideCriterion, min_eq_left hi_le_b]

/-- Breakpoint bounds and a cap bound certify an affine minorant of the capped ordered lifting
profile. -/
lemma affine_le_profile_of_breakpoints
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r : ℕ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    {A α β : ℝ} (hA_nonneg : 0 ≤ A) (hA_le : A ≤ b)
    (hα_nonneg : 0 ≤ α) (hα_le_one : α ≤ 1)
    (hbreak : ∀ h : ℕ, 1 ≤ h → h ≤ r →
      partialSum C a coverOrder h - flow_cover_excess a b C ≤ A →
      α * (partialSum C a coverOrder h - flow_cover_excess a b C) + β ≤
        ((h : ℝ) - 1) * flow_cover_excess a b C)
    (hcap : α * A + β ≤
      flow_cover_lifting_function b (flow_cover_excess a b C) (a ∘ coverOrder) A) :
    ∀ z ∈ Set.Icc (0 : ℝ) A,
      α * z + β ≤
        flow_cover_lifting_function b (flow_cover_excess a b C) (a ∘ coverOrder) z := by
  intro z hz
  have hz_b : z ∈ Set.Icc (0 : ℝ) b := ⟨hz.1, hz.2.trans hA_le⟩
  rcases profile_interval_cases
      a b C coverOrder r ha_nonneg hC hcoverOrder hordered hr hz_b with
    hfinal | ⟨h, hh, hgap | hconstant⟩
  · have hnode := hbreak r hr.1 le_rfl (hfinal.1.trans hz.2)
    have hmove :
        α * (z - (partialSum C a coverOrder r - flow_cover_excess a b C)) ≤
          z - (partialSum C a coverOrder r - flow_cover_excess a b C) :=
      mul_le_of_le_one_left (sub_nonneg.mpr hfinal.1) hα_le_one
    have hvalue := flow_cover_lifting_function_eq_affine_on_final_interval
      a b C coverOrder r z ha_nonneg hC hcoverOrder hordered hr hz_b hfinal
    rw [hvalue]
    nlinarith
  · have hh_pos : 1 ≤ h := by
      by_contra hh_zero
      have hh_eq : h = 0 := by omega
      subst h
      simp [partialSum] at hgap
      linarith [hgap.2, hz.1]
    have hnode := hbreak h hh_pos (Nat.le_of_lt hh) (hgap.1.trans hz.2)
    have hmove :
        α * (z - (partialSum C a coverOrder h - flow_cover_excess a b C)) ≤
          z - (partialSum C a coverOrder h - flow_cover_excess a b C) :=
      mul_le_of_le_one_left (sub_nonneg.mpr hgap.1) hα_le_one
    have hvalue := flow_cover_lifting_function_eq_affine_on_gap_intervals
      a b C coverOrder r z ha_nonneg hC hcoverOrder hordered hr hz_b hh_pos hh hgap
    rw [hvalue]
    nlinarith
  · by_cases hnext_cap :
        partialSum C a coverOrder (h + 1) - flow_cover_excess a b C ≤ A
    · have hnode := hbreak (h + 1) (Nat.succ_le_succ (Nat.zero_le h))
          (Nat.succ_le_of_lt hh) hnext_cap
      have hmove :
          α * z ≤
            α * (partialSum C a coverOrder (h + 1) - flow_cover_excess a b C) :=
        mul_le_mul_of_nonneg_left (le_of_lt hconstant.2) hα_nonneg
      have hvalue := flow_cover_lifting_function_eq_constant_on_cover_intervals
        a b C coverOrder r z ha_nonneg hC hcoverOrder hordered hr hz_b hh hconstant
      rw [hvalue]
      norm_num at hnode ⊢
      nlinarith
    · have hA_piece :
          A ∈ Set.Ico
            (partialSum C a coverOrder h)
            (partialSum C a coverOrder (h + 1) - flow_cover_excess a b C) :=
        ⟨hconstant.1.trans hz.2, lt_of_not_ge hnext_cap⟩
      have hA_mem : A ∈ Set.Icc (0 : ℝ) b := ⟨hA_nonneg, hA_le⟩
      have hA_value := flow_cover_lifting_function_eq_constant_on_cover_intervals
        a b C coverOrder r A ha_nonneg hC hcoverOrder hordered hr hA_mem hh hA_piece
      have hmove : α * z ≤ α * A :=
        mul_le_mul_of_nonneg_left hz.2 hα_nonneg
      rw [hA_value] at hcap
      have hvalue := flow_cover_lifting_function_eq_constant_on_cover_intervals
        a b C coverOrder r z ha_nonneg hC hcoverOrder hordered hr hz_b hh hconstant
      rw [hvalue]
      nlinarith [hmove, hcap]

/-- The secant through two adjacent gap-left breakpoints lies below the profile at every positive
gap-left breakpoint through the cut. -/
private lemma secant_le_gapLeft
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r h k : ℕ)
    (hC : IsFlowCover a b C)
    (hordered : Antitone fun j : Fin C.card ↦ a (coverOrder j))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    (hh_two : 2 ≤ h) (hh_cut : h ≤ r) (hk_pos : 1 ≤ k) (hk_cut : k ≤ r) :
    (flow_cover_excess a b C / weight C a coverOrder h) *
          (partialSum C a coverOrder k - flow_cover_excess a b C) +
        flow_cover_excess a b C *
          (((h - 1 : ℕ) : ℝ) -
            (partialSum C a coverOrder h - flow_cover_excess a b C) /
              weight C a coverOrder h) ≤
      ((k : ℝ) - 1) * flow_cover_excess a b C := by
  have hlam_pos : 0 < flow_cover_excess a b C := flow_cover_excess_pos a b C hC
  have hh_pos : 1 ≤ h := by omega
  have hh_pred_cut : h - 1 < r := by omega
  have hweight_gt :
      flow_cover_excess a b C < weight C a coverOrder h := by
    have hweight := coverWeight_gt_excess_before_cutIndex
      (a := a) (b := b) (C := C) (coverOrder := coverOrder) (r := r)
      hordered hr hh_pred_cut
    simpa [Nat.sub_add_cancel hh_pos] using hweight
  have hweight_pos : 0 < weight C a coverOrder h := hlam_pos.trans hweight_gt
  have hslope_nonneg :
      0 ≤ flow_cover_excess a b C / weight C a coverOrder h :=
    div_nonneg hlam_pos.le hweight_pos.le
  have hnormalize :
      (flow_cover_excess a b C / weight C a coverOrder h) *
            (partialSum C a coverOrder k - flow_cover_excess a b C) +
          flow_cover_excess a b C *
            (((h - 1 : ℕ) : ℝ) -
              (partialSum C a coverOrder h - flow_cover_excess a b C) /
                weight C a coverOrder h) =
        (((h - 1 : ℕ) : ℝ) * flow_cover_excess a b C) +
          (flow_cover_excess a b C / weight C a coverOrder h) *
            (partialSum C a coverOrder k - partialSum C a coverOrder h) := by
    field_simp
    ring
  rw [hnormalize]
  by_cases hkh : k ≤ h
  · have hgap := mul_weight_le_prefix_sub
      a C coverOrder hordered hk_pos hkh (hh_cut.trans hr.2.1)
    have hgap' :
        partialSum C a coverOrder k - partialSum C a coverOrder h ≤
          -((h - k : ℕ) : ℝ) * weight C a coverOrder h := by
      linarith
    have hscaled := mul_le_mul_of_nonneg_left hgap' hslope_nonneg
    have hcancel :
        (flow_cover_excess a b C / weight C a coverOrder h) *
            weight C a coverOrder h = flow_cover_excess a b C := by
      field_simp
    have hscaled' :
        (flow_cover_excess a b C / weight C a coverOrder h) *
            (partialSum C a coverOrder k - partialSum C a coverOrder h) ≤
          -((h - k : ℕ) : ℝ) * flow_cover_excess a b C := by
      calc
        _ ≤ (flow_cover_excess a b C / weight C a coverOrder h) *
            (-((h - k : ℕ) : ℝ) * weight C a coverOrder h) := hscaled
        _ = -((h - k : ℕ) : ℝ) * flow_cover_excess a b C := by
          calc
            _ = -((h - k : ℕ) : ℝ) *
                ((flow_cover_excess a b C / weight C a coverOrder h) *
                  weight C a coverOrder h) := by ring
            _ = _ := by rw [hcancel]
    have hcast : (((h - 1 : ℕ) : ℝ) - (h - k : ℕ)) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hh_pos, Nat.cast_sub hkh]
      ring
    nlinarith [hscaled']
  · have hhk : h ≤ k := le_of_not_ge hkh
    have hgap := prefix_sub_le_mul_weight
      a C coverOrder hordered hh_pos hhk (hk_cut.trans hr.2.1)
    have hscaled := mul_le_mul_of_nonneg_left hgap hslope_nonneg
    have hcancel :
        (flow_cover_excess a b C / weight C a coverOrder h) *
            weight C a coverOrder h = flow_cover_excess a b C := by
      field_simp
    have hscaled' :
        (flow_cover_excess a b C / weight C a coverOrder h) *
            (partialSum C a coverOrder k - partialSum C a coverOrder h) ≤
          ((k - h : ℕ) : ℝ) * flow_cover_excess a b C := by
      calc
        _ ≤ (flow_cover_excess a b C / weight C a coverOrder h) *
            (((k - h : ℕ) : ℝ) * weight C a coverOrder h) := hscaled
        _ = ((k - h : ℕ) : ℝ) *
            ((flow_cover_excess a b C / weight C a coverOrder h) *
              weight C a coverOrder h) := by ring
        _ = _ := by rw [hcancel]
    have hcast : (((h - 1 : ℕ) : ℝ) + (k - h : ℕ)) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hh_pos, Nat.cast_sub hhk]
      ring
    nlinarith [hscaled']

/-- The secant through adjacent gap-left breakpoints is an affine minorant with two distinct
contacts when both breakpoints fit within the outside capacity. -/
private lemma outsideCriterion_of_gapSecant
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r : ℕ)
    (i : Fin n)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hi_pos : 0 < a i)
    (hi_le_b : a i ≤ b)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun j : Fin C.card ↦ a (coverOrder j))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    {h : ℕ} (hh_two : 2 ≤ h) (hh_cut : h ≤ r)
    (hh_cap : partialSum C a coverOrder h - flow_cover_excess a b C ≤ a i) :
    outsideCriterion a b C coverOrder i
      (flow_cover_excess a b C / weight C a coverOrder h)
      (flow_cover_excess a b C *
        (((h - 1 : ℕ) : ℝ) -
          (partialSum C a coverOrder h - flow_cover_excess a b C) /
            weight C a coverOrder h)) := by
  let lam := flow_cover_excess a b C
  let wh := weight C a coverOrder h
  let q : ℕ → ℝ := fun k ↦ partialSum C a coverOrder k - lam
  let slope := lam / wh
  let intercept := lam * (((h - 1 : ℕ) : ℝ) - q h / wh)
  have hb_nonneg : 0 ≤ b := (hi_pos.trans_le hi_le_b).le
  have hlam_pos : 0 < lam := by
    simpa [lam] using flow_cover_excess_pos a b C hC
  have hh_pos : 1 ≤ h := by omega
  have hh_pred_cut : h - 1 < r := by omega
  have hweight_gt : lam < wh := by
    have hweight := coverWeight_gt_excess_before_cutIndex
      (a := a) (b := b) (C := C) (coverOrder := coverOrder) (r := r)
      hordered hr hh_pred_cut
    simpa [lam, wh, Nat.sub_add_cancel hh_pos] using hweight
  have hwh_pos : 0 < wh := hlam_pos.trans hweight_gt
  have hslope_nonneg : 0 ≤ slope := div_nonneg hlam_pos.le hwh_pos.le
  have hslope_le_one : slope ≤ 1 := (div_le_one hwh_pos).2 hweight_gt.le
  have hbreak : ∀ k : ℕ, 1 ≤ k → k ≤ r → q k ≤ b →
      slope * q k + intercept ≤ ((k : ℝ) - 1) * lam := by
    intro k hk_pos hk_cut hk_b
    simpa [lam, wh, q, slope, intercept] using
      secant_le_gapLeft
        a b C coverOrder r h k hC hordered hr hh_two hh_cut hk_pos hk_cut
  have hqr_mem : q r ∈ Set.Icc (0 : ℝ) b := by
    simpa [lam, q] using
      gapLeft_mem_Icc
        a b C coverOrder r ha_nonneg hcoverOrder hordered hr hr.1 le_rfl
  have hnode_r := hbreak r hr.1 le_rfl hqr_mem.2
  have hmove : slope * (b - q r) ≤ b - q r :=
    mul_le_of_le_one_left (sub_nonneg.mpr hqr_mem.2) hslope_le_one
  have hb_value := flow_cover_lifting_function_eq_affine_on_final_interval
    a b C coverOrder r b ha_nonneg hC hcoverOrder hordered hr
      ⟨hb_nonneg, le_rfl⟩ ⟨hqr_mem.2, le_rfl⟩
  have hcap : slope * b + intercept ≤
      flow_cover_lifting_function b lam (a ∘ coverOrder) b := by
    rw [hb_value]
    dsimp [lam, q] at hnode_r hmove ⊢
    nlinarith
  have hvalid : ∀ z ∈ Set.Icc (0 : ℝ) (a i),
      slope * z + intercept ≤
        flow_cover_lifting_function b lam (a ∘ coverOrder) z := by
    intro z hz
    exact affine_le_profile_of_breakpoints
      a b C coverOrder r ha_nonneg hC hcoverOrder hordered hr
      hb_nonneg le_rfl hslope_nonneg hslope_le_one hbreak hcap z
      ⟨hz.1, hz.2.trans hi_le_b⟩
  have hprev_pos : 1 ≤ h - 1 := by omega
  have hprev_cut : h - 1 ≤ r := by omega
  have hqprev_mem : q (h - 1) ∈ Set.Icc (0 : ℝ) b := by
    simpa [lam, q] using
      gapLeft_mem_Icc
        a b C coverOrder r ha_nonneg hcoverOrder hordered hr hprev_pos hprev_cut
  have hqh_mem : q h ∈ Set.Icc (0 : ℝ) b := by
    simpa [lam, q] using
      gapLeft_mem_Icc
        a b C coverOrder r ha_nonneg hcoverOrder hordered hr hh_pos hh_cut
  have hsum : partialSum C a coverOrder h =
      partialSum C a coverOrder (h - 1) + wh := by
    have hsum' := partialSum_succ C a coverOrder (h - 1)
    simpa [wh, Nat.sub_add_cancel hh_pos] using hsum'
  have hq_lt : q (h - 1) < q h := by
    dsimp [q]
    linarith
  have hqprev_cap : q (h - 1) ≤ a i := (le_of_lt hq_lt).trans hh_cap
  have hprev_value := liftingFunction_at_gap_left
    a b C coverOrder r ha_nonneg hC hcoverOrder hordered hr hprev_pos hprev_cut
  have hh_value := liftingFunction_at_gap_left
    a b C coverOrder r ha_nonneg hC hcoverOrder hordered hr hh_pos hh_cut
  have hline_h : slope * q h + intercept = ((h : ℝ) - 1) * lam := by
    dsimp [slope, intercept]
    rw [Nat.cast_sub hh_pos]
    field_simp [ne_of_gt hwh_pos]
    ring
  have hline_prev :
      slope * q (h - 1) + intercept = (((h - 1 : ℕ) : ℝ) - 1) * lam := by
    have hqdiff : q h - q (h - 1) = wh := by
      dsimp [q]
      linarith
    have hslope_weight : slope * wh = lam := by
      dsimp [slope]
      field_simp [ne_of_gt hwh_pos]
    calc
      slope * q (h - 1) + intercept =
          slope * q h + intercept - slope * wh := by
        rw [← hqdiff]
        ring
      _ = ((h : ℝ) - 1) * lam - lam := by rw [hline_h, hslope_weight]
      _ = (((h - 1 : ℕ) : ℝ) - 1) * lam := by
        rw [Nat.cast_sub hh_pos]
        ring
  dsimp [outsideCriterion]
  refine ⟨?_, q (h - 1), ?_, q h, ?_, ne_of_lt hq_lt, ?_, ?_⟩
  · simpa [slope, intercept, lam, wh, q] using hvalid
  · exact ⟨hqprev_mem.1, hqprev_cap⟩
  · exact ⟨hqh_mem.1, hh_cap⟩
  · rw [hline_prev]
    simpa [lam, q] using hprev_value.symm
  · rw [hline_h]
    simpa [lam, q] using hh_value.symm

/-- The slope-one gap line supplies a valid affine minorant and two contacts when the outside
capacity ends strictly after the gap starts and within that piece. -/
private lemma outsideCriterion_of_gapLine
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r : ℕ)
    (i : Fin n)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hi_pos : 0 < a i)
    (hi_le_b : a i ≤ b)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun j : Fin C.card ↦ a (coverOrder j))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    {ell : ℕ}
    (hleft : partialSum C a coverOrder ell - flow_cover_excess a b C < a i)
    (hell : ell = r ∨ ell < r ∧ a i ≤ partialSum C a coverOrder ell) :
    outsideCriterion a b C coverOrder i 1
      ((ell : ℝ) * flow_cover_excess a b C - partialSum C a coverOrder ell) := by
  let lam := flow_cover_excess a b C
  let q : ℕ → ℝ := fun k ↦ partialSum C a coverOrder k - lam
  let intercept := (ell : ℝ) * lam - partialSum C a coverOrder ell
  have hell_pos : 1 ≤ ell := by
    rcases hell with rfl | ⟨hell_cut, hA_mu⟩
    · exact hr.1
    · by_contra hell_zero
      have hell_eq : ell = 0 := by omega
      subst ell
      simp [partialSum] at hA_mu
      linarith
  have hell_cut : ell ≤ r := by
    rcases hell with rfl | ⟨hell_lt, -⟩
    · exact le_rfl
    · exact Nat.le_of_lt hell_lt
  have hbreak : ∀ k : ℕ, 1 ≤ k → k ≤ r → q k ≤ a i →
      q k + intercept ≤ ((k : ℝ) - 1) * lam := by
    intro k hk_pos hk_cut hk_cap
    have hk_ell : k ≤ ell := by
      rcases hell with rfl | ⟨hell_lt, hA_mu⟩
      · exact hk_cut
      · by_contra hk_not
        have hell_succ_k : ell + 1 ≤ k := by omega
        have hweight_gt := coverWeight_gt_excess_before_cutIndex
          (a := a) (b := b) (C := C) (coverOrder := coverOrder) (r := r)
          hordered hr hell_lt
        have hprefix := partialSum_mono_of_nonneg
          (a := a) (C := C) (coverOrder := coverOrder)
          ha_nonneg hell_succ_k (hk_cut.trans hr.2.1)
        rw [partialSum_succ] at hprefix
        dsimp [q, lam] at hk_cap
        linarith
    have hpref := adjustedPrefix_mono_through_cut
      a b C coverOrder r hordered hr hk_ell hell_cut
    dsimp [q, intercept, lam]
    nlinarith
  have hq_mem : q ell ∈ Set.Icc (0 : ℝ) b := by
    simpa [q, lam] using
      gapLeft_mem_Icc
        a b C coverOrder r ha_nonneg hcoverOrder hordered hr hell_pos hell_cut
  have hA_mem : a i ∈ Set.Icc (0 : ℝ) b := ⟨hi_pos.le, hi_le_b⟩
  have hA_value :
      flow_cover_lifting_function b lam (a ∘ coverOrder) (a i) = a i + intercept := by
    rcases hell with rfl | ⟨hell_lt, hA_mu⟩
    · have hfinal : a i ∈ Set.Icc (q ell) b := ⟨le_of_lt hleft, hi_le_b⟩
      have hvalue := flow_cover_lifting_function_eq_affine_on_final_interval
        a b C coverOrder ell (a i) ha_nonneg hC hcoverOrder hordered hr hA_mem
          (by simpa [q, lam] using hfinal)
      convert hvalue using 1
      simp [intercept, lam]
      ring
    · by_cases hA_lt : a i < partialSum C a coverOrder ell
      · have hpiece : a i ∈ Set.Ico (q ell) (partialSum C a coverOrder ell) :=
          ⟨le_of_lt hleft, hA_lt⟩
        have hvalue := flow_cover_lifting_function_eq_affine_on_gap_intervals
          a b C coverOrder r (a i) ha_nonneg hC hcoverOrder hordered hr hA_mem
            hell_pos hell_lt (by simpa [q, lam] using hpiece)
        convert hvalue using 1
        simp [intercept, lam]
        ring
      · have hA_eq : a i = partialSum C a coverOrder ell :=
          le_antisymm hA_mu (le_of_not_gt hA_lt)
        have hweight_gt := coverWeight_gt_excess_before_cutIndex
          (a := a) (b := b) (C := C) (coverOrder := coverOrder) (r := r)
          hordered hr hell_lt
        have hpiece : a i ∈ Set.Ico
            (partialSum C a coverOrder ell)
            (partialSum C a coverOrder (ell + 1) - lam) := by
          rw [hA_eq, partialSum_succ]
          exact ⟨le_rfl, by linarith⟩
        have hvalue := flow_cover_lifting_function_eq_constant_on_cover_intervals
          a b C coverOrder r (a i) ha_nonneg hC hcoverOrder hordered hr hA_mem
            hell_lt (by simpa [lam] using hpiece)
        rw [hA_eq] at hvalue ⊢
        simpa [intercept, lam] using hvalue
  have hvalid : ∀ z ∈ Set.Icc (0 : ℝ) (a i),
      z + intercept ≤
        flow_cover_lifting_function b lam (a ∘ coverOrder) z := by
    have hvalid' := affine_le_profile_of_breakpoints
      a b C coverOrder r ha_nonneg hC hcoverOrder hordered hr
      (A := a i) (α := 1) (β := intercept)
      hi_pos.le hi_le_b (by norm_num) (by norm_num)
      (fun k hk_pos hk_cut hk_cap ↦ by
        norm_num
        exact hbreak k hk_pos hk_cut hk_cap)
      (by nlinarith [hA_value])
    intro z hz
    simpa [lam] using hvalid' z hz
  have hq_value := liftingFunction_at_gap_left
    a b C coverOrder r ha_nonneg hC hcoverOrder hordered hr hell_pos hell_cut
  have hline_q : q ell + intercept = ((ell : ℝ) - 1) * lam := by
    dsimp [q, intercept]
    ring
  dsimp [outsideCriterion]
  refine ⟨?_, q ell, ?_, a i, ⟨hi_pos.le, le_rfl⟩, ne_of_lt hleft, ?_, ?_⟩
  · simpa [intercept, lam] using hvalid
  · exact ⟨hq_mem.1, le_of_lt hleft⟩
  · norm_num
    rw [hline_q]
    simpa [q, lam] using hq_value.symm
  · simpa [intercept, lam] using hA_value.symm

/-- When the outside capacity ends strictly after a gap and at or before the next gap-left
breakpoint, the secant from that gap’s left endpoint to the capacity gives a valid affine minorant
with two contacts. -/
private lemma outsideCriterion_of_endpointSecant
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r : ℕ)
    (i : Fin n)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hi_pos : 0 < a i)
    (hi_le_b : a i ≤ b)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun j : Fin C.card ↦ a (coverOrder j))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    {ell : ℕ} (hell_pos : 1 ≤ ell) (hell_cut : ell < r)
    (hmu_lt : partialSum C a coverOrder ell < a i)
    (hcap_next :
      a i ≤ partialSum C a coverOrder (ell + 1) - flow_cover_excess a b C) :
    outsideCriterion a b C coverOrder i
      (flow_cover_excess a b C /
        (a i + flow_cover_excess a b C - partialSum C a coverOrder ell))
      ((ell : ℝ) * flow_cover_excess a b C -
        (flow_cover_excess a b C * a i) /
          (a i + flow_cover_excess a b C - partialSum C a coverOrder ell)) := by
  let lam := flow_cover_excess a b C
  let q : ℕ → ℝ := fun k ↦ partialSum C a coverOrder k - lam
  let d := a i + lam - partialSum C a coverOrder ell
  let slope := lam / d
  let intercept := (ell : ℝ) * lam - slope * a i
  have hlam_pos : 0 < lam := by
    simpa [lam] using flow_cover_excess_pos a b C hC
  have hd_gt_lam : lam < d := by
    dsimp [d, lam]
    linarith
  have hd_pos : 0 < d := hlam_pos.trans hd_gt_lam
  have hslope_nonneg : 0 ≤ slope := div_nonneg hlam_pos.le hd_pos.le
  have hslope_le_one : slope ≤ 1 := (div_le_one hd_pos).2 hd_gt_lam.le
  have hnext_cut : ell + 1 ≤ r := Nat.succ_le_of_lt hell_cut
  have hnext_card : ell + 1 ≤ C.card := hnext_cut.trans hr.2.1
  have hd_le_nextWeight : d ≤ weight C a coverOrder (ell + 1) := by
    dsimp [d, lam]
    rw [partialSum_succ] at hcap_next
    linarith
  have hbreak : ∀ k : ℕ, 1 ≤ k → k ≤ r → q k ≤ a i →
      slope * q k + intercept ≤ ((k : ℝ) - 1) * lam := by
    intro k hk_pos hk_cut hk_cap
    by_cases hkell : k ≤ ell
    · have hell_card : ell ≤ C.card := (Nat.le_of_lt hell_cut).trans hr.2.1
      have hsum := mul_weight_le_prefix_sub
        a C coverOrder hordered hk_pos hkell hell_card
      have hweight_order :
          weight C a coverOrder (ell + 1) ≤ weight C a coverOrder ell :=
        weight_antitone_between a C coverOrder hordered hell_pos
          (Nat.le_succ ell) hnext_card
      have hd_le_weight : d ≤ weight C a coverOrder ell :=
        hd_le_nextWeight.trans hweight_order
      have hcount_nonneg : 0 ≤ (((ell - k : ℕ) : ℝ)) := Nat.cast_nonneg _
      have hmul := mul_le_mul_of_nonneg_left hd_le_weight hcount_nonneg
      have hgap :
          ((ell - k : ℕ) : ℝ) * d ≤
            partialSum C a coverOrder ell - partialSum C a coverOrder k :=
        hmul.trans hsum
      have hgap' :
          partialSum C a coverOrder k - partialSum C a coverOrder ell ≤
            -((ell - k : ℕ) : ℝ) * d := by
        linarith
      have hscaled := mul_le_mul_of_nonneg_left hgap' hslope_nonneg
      have hcancel : slope * d = lam := by
        dsimp [slope]
        field_simp [ne_of_gt hd_pos]
      have hscaled' :
          slope * (partialSum C a coverOrder k - partialSum C a coverOrder ell) ≤
            -((ell - k : ℕ) : ℝ) * lam := by
        calc
          _ ≤ slope * (-((ell - k : ℕ) : ℝ) * d) := hscaled
          _ = -((ell - k : ℕ) : ℝ) * (slope * d) := by ring
          _ = _ := by rw [hcancel]
      have hnormalize :
          slope * q k + intercept =
            (ell : ℝ) * lam - lam +
              slope * (partialSum C a coverOrder k - partialSum C a coverOrder ell) := by
        calc
          slope * q k + intercept =
              (ell : ℝ) * lam +
                slope * (partialSum C a coverOrder k - lam - a i) := by
            dsimp [q, intercept]
            ring
          _ = (ell : ℝ) * lam - slope * d +
                slope * (partialSum C a coverOrder k - partialSum C a coverOrder ell) := by
            dsimp [d]
            ring
          _ = _ := by rw [hcancel]
      have hcast :
          (ell : ℝ) - 1 - (ell - k : ℕ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hkell]
        ring
      rw [hnormalize]
      nlinarith [hscaled']
    · have hell_lt_k : ell < k := lt_of_not_ge hkell
      have hk_eq : k = ell + 1 := by
        by_contra hk_ne
        have hell_succ_lt_k : ell + 1 < k := by omega
        have hk_pred_cut : k - 1 < r := by omega
        have hweight_gt' := coverWeight_gt_excess_before_cutIndex
          (a := a) (b := b) (C := C) (coverOrder := coverOrder) (r := r)
          hordered hr hk_pred_cut
        have hweight_gt : lam < weight C a coverOrder k := by
          simpa [lam, Nat.sub_add_cancel hk_pos] using hweight_gt'
        have hsum := mul_weight_le_prefix_sub
          a C coverOrder hordered (Nat.succ_le_succ (Nat.zero_le ell))
            (Nat.le_of_lt hell_succ_lt_k) (hk_cut.trans hr.2.1)
        have hcount_pos : 0 < (((k - (ell + 1) : ℕ) : ℝ)) := by
          exact_mod_cast Nat.sub_pos_of_lt hell_succ_lt_k
        dsimp [q, lam] at hk_cap hcap_next
        have hweight_pos : 0 < weight C a coverOrder k := hlam_pos.trans hweight_gt
        nlinarith
      subst k
      have hq_eq : q (ell + 1) = a i := le_antisymm hk_cap (by
        simpa [q, lam] using hcap_next)
      rw [hq_eq]
      dsimp [intercept]
      push_cast
      ring_nf
      exact le_rfl
  have hA_mem : a i ∈ Set.Icc (0 : ℝ) b := ⟨hi_pos.le, hi_le_b⟩
  have hA_value :
      flow_cover_lifting_function b lam (a ∘ coverOrder) (a i) =
        (ell : ℝ) * lam := by
    by_cases hcap_strict : a i < q (ell + 1)
    · have hpiece : a i ∈ Set.Ico
          (partialSum C a coverOrder ell)
          (partialSum C a coverOrder (ell + 1) - flow_cover_excess a b C) := by
        exact ⟨hmu_lt.le, by simpa [q, lam] using hcap_strict⟩
      exact flow_cover_lifting_function_eq_constant_on_cover_intervals
        a b C coverOrder r (a i) ha_nonneg hC hcoverOrder hordered hr hA_mem
          hell_cut hpiece
    · have hA_eq : a i = q (ell + 1) :=
        le_antisymm hcap_next (le_of_not_gt hcap_strict)
      have hnext_value := liftingFunction_at_gap_left
        a b C coverOrder r ha_nonneg hC hcoverOrder hordered hr
          (Nat.succ_le_succ (Nat.zero_le ell)) hnext_cut
      rw [hA_eq]
      simpa [q, lam] using hnext_value
  have hline_A : slope * a i + intercept = (ell : ℝ) * lam := by
    dsimp [intercept]
    ring
  have hvalid : ∀ z ∈ Set.Icc (0 : ℝ) (a i),
      slope * z + intercept ≤
        flow_cover_lifting_function b lam (a ∘ coverOrder) z := by
    exact affine_le_profile_of_breakpoints
      a b C coverOrder r ha_nonneg hC hcoverOrder hordered hr
      (A := a i) (α := slope) (β := intercept)
      hi_pos.le hi_le_b hslope_nonneg hslope_le_one hbreak
      (by rw [hline_A, hA_value])
  have hq_mem : q ell ∈ Set.Icc (0 : ℝ) b := by
    simpa [q, lam] using gapLeft_mem_Icc
      a b C coverOrder r ha_nonneg hcoverOrder hordered hr hell_pos
        (Nat.le_of_lt hell_cut)
  have hq_value := liftingFunction_at_gap_left
    a b C coverOrder r ha_nonneg hC hcoverOrder hordered hr hell_pos
      (Nat.le_of_lt hell_cut)
  have hq_lt_A : q ell < a i := by
    dsimp [q, lam]
    linarith
  have hline_q : slope * q ell + intercept = ((ell : ℝ) - 1) * lam := by
    have hqdiff : a i - q ell = d := by
      dsimp [q, d]
      ring
    have hslope_d : slope * d = lam := by
      dsimp [slope]
      field_simp [ne_of_gt hd_pos]
    dsimp [intercept]
    rw [← hqdiff] at hslope_d
    nlinarith
  have hintercept_eq :
      (ell : ℝ) * flow_cover_excess a b C -
          (flow_cover_excess a b C * a i) /
            (a i + flow_cover_excess a b C - partialSum C a coverOrder ell) =
        intercept := by
    dsimp [intercept, slope, d, lam]
    ring
  dsimp [outsideCriterion]
  refine ⟨?_, q ell, ?_, a i, ⟨hi_pos.le, le_rfl⟩, ne_of_lt hq_lt_A, ?_, ?_⟩
  · intro z hz
    rw [hintercept_eq]
    simpa [slope, lam, d] using hvalid z hz
  · exact ⟨hq_mem.1, le_of_lt hq_lt_A⟩
  · rw [hintercept_eq, hline_q]
    simpa [q, lam] using hq_value.symm
  · rw [hintercept_eq, hline_A]
    simpa [lam] using hA_value.symm

/-- A valid slope-one gap line cannot extend beyond the right endpoint of that gap. -/
private lemma cap_le_prefix_of_gapLine
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r h : ℕ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun j : Fin C.card ↦ a (coverOrder j))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    {A : ℝ} (hA_nonneg : 0 ≤ A) (hA_le : A ≤ b) (hh : h < r)
    (hvalid : ∀ z ∈ Set.Icc (0 : ℝ) A,
      z + ((h : ℝ) * flow_cover_excess a b C - partialSum C a coverOrder h) ≤
        flow_cover_lifting_function b (flow_cover_excess a b C) (a ∘ coverOrder) z) :
    A ≤ partialSum C a coverOrder h := by
  by_contra hA_not
  have hmu_lt : partialSum C a coverOrder h < A := lt_of_not_ge hA_not
  have hweight_gt := coverWeight_gt_excess_before_cutIndex
    (a := a) (b := b) (C := C) (coverOrder := coverOrder) (r := r)
    hordered hr hh
  by_cases hA_next :
      A < partialSum C a coverOrder (h + 1) - flow_cover_excess a b C
  · have hA_piece : A ∈ Set.Ico
        (partialSum C a coverOrder h)
        (partialSum C a coverOrder (h + 1) - flow_cover_excess a b C) :=
      ⟨hmu_lt.le, hA_next⟩
    have hA_value := flow_cover_lifting_function_eq_constant_on_cover_intervals
      a b C coverOrder r A ha_nonneg hC hcoverOrder hordered hr
        ⟨hA_nonneg, hA_le⟩ hh hA_piece
    have hbound := hvalid A ⟨hA_nonneg, le_rfl⟩
    rw [hA_value] at hbound
    linarith
  · let qnext := partialSum C a coverOrder (h + 1) - flow_cover_excess a b C
    have hqnext_le : qnext ≤ A := le_of_not_gt hA_next
    have hqnext_mem := gapLeft_mem_Icc
      a b C coverOrder r ha_nonneg hcoverOrder hordered hr
        (Nat.succ_le_succ (Nat.zero_le h)) (Nat.succ_le_of_lt hh)
    have hqnext_value := liftingFunction_at_gap_left
      a b C coverOrder r ha_nonneg hC hcoverOrder hordered hr
        (Nat.succ_le_succ (Nat.zero_le h)) (Nat.succ_le_of_lt hh)
    have hbound := hvalid qnext ⟨hqnext_mem.1, hqnext_le⟩
    dsimp [qnext] at hbound
    rw [hqnext_value] at hbound
    rw [partialSum_succ] at hbound
    push_cast at hbound
    linarith

/-- An affine minorant of the ordered profile on the outside capacity interval with contacts at `u
< v` belongs to one of the four admissible coefficient families. -/
private lemma admissiblePair_of_contacts
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r : ℕ)
    (i : Fin n)
    (α β u v : ℝ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hi_pos : 0 < a i)
    (hi_le_b : a i ≤ b)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun j : Fin C.card ↦ a (coverOrder j))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r)
    (hvalid : ∀ z ∈ Set.Icc (0 : ℝ) (a i),
      α * z + β ≤
        flow_cover_lifting_function b (flow_cover_excess a b C) (a ∘ coverOrder) z)
    (hu : u ∈ Set.Icc (0 : ℝ) (a i))
    (hv : v ∈ Set.Icc (0 : ℝ) (a i))
    (huv : u < v)
    (hu_contact : α * u + β =
      flow_cover_lifting_function b (flow_cover_excess a b C) (a ∘ coverOrder) u)
    (hv_contact : α * v + β =
      flow_cover_lifting_function b (flow_cover_excess a b C) (a ∘ coverOrder) v) :
    OrderedFlowCover.admissiblePair a b C coverOrder r i α β := by
  let lam := flow_cover_excess a b C
  let q : ℕ → ℝ := fun k ↦ partialSum C a coverOrder k - lam
  have hlam_pos : 0 < lam := by
    simpa [lam] using flow_cover_excess_pos a b C hC
  have hu_b : u ∈ Set.Icc (0 : ℝ) b := ⟨hu.1, hu.2.trans hi_le_b⟩
  have hv_b : v ∈ Set.Icc (0 : ℝ) b := ⟨hv.1, hv.2.trans hi_le_b⟩
  rcases profile_interval_cases
      a b C coverOrder r ha_nonneg hC hcoverOrder hordered hr hu_b with
    hfinal | ⟨h, hh, hgap | hconstant⟩
  · -- Two contacts after the final breakpoint determine the terminal slope-one family.
    have hv_final : v ∈ Set.Icc (q r) b := ⟨hfinal.1.trans (le_of_lt huv), hv_b.2⟩
    have hu_value := flow_cover_lifting_function_eq_affine_on_final_interval
      a b C coverOrder r u ha_nonneg hC hcoverOrder hordered hr hu_b
        (by simpa [q, lam] using hfinal)
    have hv_value := flow_cover_lifting_function_eq_affine_on_final_interval
      a b C coverOrder r v ha_nonneg hC hcoverOrder hordered hr hv_b
        (by simpa [q, lam] using hv_final)
    have hα : α = 1 := by
      rw [hu_value] at hu_contact
      rw [hv_value] at hv_contact
      nlinarith
    have hβ : β = (r : ℝ) * lam - partialSum C a coverOrder r := by
      rw [hu_value, hα] at hu_contact
      linarith
    unfold OrderedFlowCover.admissiblePair
    exact Or.inr (Or.inr (Or.inl ⟨r, by linarith [hfinal.1, huv, hv.2], Or.inl rfl,
      hα, by simpa [lam] using hβ⟩))
  · have hh_pos : 1 ≤ h := by
      by_contra hh_zero
      have hh_eq : h = 0 := by omega
      subst h
      simp [partialSum] at hgap
      linarith [hgap.2, hu.1]
    have hq_mem := gapLeft_mem_Icc
      a b C coverOrder r ha_nonneg hcoverOrder hordered hr hh_pos (Nat.le_of_lt hh)
    have hq_value := liftingFunction_at_gap_left
      a b C coverOrder r ha_nonneg hC hcoverOrder hordered hr hh_pos (Nat.le_of_lt hh)
    have hu_value := flow_cover_lifting_function_eq_affine_on_gap_intervals
      a b C coverOrder r u ha_nonneg hC hcoverOrder hordered hr hu_b hh_pos hh hgap
    by_cases hu_left : u = q h
    · subst u
      by_cases hv_mu : v ≤ partialSum C a coverOrder h
      · have hv_value := liftingFunction_on_closed_gap
          a b C coverOrder r h ha_nonneg hC hcoverOrder hordered hr hh_pos hh hv_b
            ⟨by simpa [q, lam] using le_of_lt huv, hv_mu⟩
        have hα : α = 1 := by
          rw [hq_value] at hu_contact
          rw [hv_value] at hv_contact
          dsimp [q, lam] at hu_contact huv
          nlinarith
        have hβ : β = (h : ℝ) * lam - partialSum C a coverOrder h := by
          rw [hα] at hu_contact
          rw [hq_value] at hu_contact
          dsimp [q, lam] at hu_contact
          linarith
        have hcap_le := cap_le_prefix_of_gapLine
          a b C coverOrder r h ha_nonneg hC hcoverOrder hordered hr
            hi_pos.le hi_le_b hh (by
              intro z hz
              simpa [hα, hβ, lam] using hvalid z hz)
        unfold OrderedFlowCover.admissiblePair
        exact Or.inr (Or.inr (Or.inl ⟨h, huv.trans_le hv.2,
          Or.inr ⟨hh, hcap_le⟩, hα, by simpa [lam] using hβ⟩))
      · have hmu_lt_v : partialSum C a coverOrder h < v := lt_of_not_ge hv_mu
        let qnext := q (h + 1)
        by_cases hv_next : v < qnext
        · have hv_value := liftingFunction_on_closed_plateau
            a b C coverOrder r h ha_nonneg hC hcoverOrder hordered hr hh hv_b
              ⟨hmu_lt_v.le, le_of_lt hv_next⟩
          have hα_pos : 0 < α := by
            rw [hq_value] at hu_contact
            rw [hv_value] at hv_contact
            dsimp [q, lam] at hu_contact huv
            nlinarith
          have hA_eq : a i = v := by
            apply le_antisymm
            · by_contra hA_not
              have hv_A : v < a i := lt_of_not_ge hA_not
              by_cases hA_next : a i < qnext
              · have hA_value := liftingFunction_on_closed_plateau
                  a b C coverOrder r h ha_nonneg hC hcoverOrder hordered hr hh
                    ⟨hi_pos.le, hi_le_b⟩ ⟨hmu_lt_v.le.trans (le_of_lt hv_A), le_of_lt hA_next⟩
                have hA_bound := hvalid (a i) ⟨hi_pos.le, le_rfl⟩
                rw [hA_value] at hA_bound
                rw [hv_value] at hv_contact
                nlinarith
              · have hqnext_le : qnext ≤ a i := le_of_not_gt hA_next
                have hqnext_mem := gapLeft_mem_Icc
                  a b C coverOrder r ha_nonneg hcoverOrder hordered hr
                    (Nat.succ_le_succ (Nat.zero_le h)) (Nat.succ_le_of_lt hh)
                have hqnext_value := liftingFunction_at_gap_left
                  a b C coverOrder r ha_nonneg hC hcoverOrder hordered hr
                    (Nat.succ_le_succ (Nat.zero_le h)) (Nat.succ_le_of_lt hh)
                have hqnext_bound := hvalid qnext ⟨hqnext_mem.1, hqnext_le⟩
                rw [hqnext_value] at hqnext_bound
                push_cast at hqnext_bound
                rw [hv_value] at hv_contact
                dsimp [qnext, q, lam] at hqnext_bound hv_next
                nlinarith
            · exact hv.2
          have hden_pos :
              0 < a i + lam - partialSum C a coverOrder h := by
            rw [hA_eq]
            dsimp [q, lam] at huv
            linarith
          have hu_contact' :
              α * (partialSum C a coverOrder h - lam) + β =
                ((h : ℝ) - 1) * lam := by
            simpa [q, lam] using hu_contact.trans hq_value
          have hv_contact' : α * a i + β = (h : ℝ) * lam := by
            calc
              α * a i + β = α * v + β := by rw [hA_eq]
              _ = flow_cover_lifting_function b
                  (flow_cover_excess a b C) (a ∘ coverOrder) v := hv_contact
              _ = (h : ℝ) * lam := by simpa [lam] using hv_value
          have hα : α = lam / (a i + lam - partialSum C a coverOrder h) := by
            apply (eq_div_iff (ne_of_gt hden_pos)).2
            nlinarith only [hu_contact', hv_contact']
          have hβ : β = (h : ℝ) * lam -
              (lam * a i) / (a i + lam - partialSum C a coverOrder h) := by
            calc
              β = (h : ℝ) * lam -
                  (lam / (a i + lam - partialSum C a coverOrder h)) * a i := by
                rw [← hα]
                linarith only [hv_contact']
              _ = (h : ℝ) * lam -
                  (lam * a i) / (a i + lam - partialSum C a coverOrder h) := by ring
          unfold OrderedFlowCover.admissiblePair
          exact Or.inr (Or.inr (Or.inr ⟨h, hh_pos, hh, hmu_lt_v.trans_eq hA_eq.symm,
            by simpa [q, lam, hA_eq] using le_of_lt hv_next, hα, by simpa [lam] using hβ⟩))
        · have hqnext_le_v : qnext ≤ v := le_of_not_gt hv_next
          have hqnext_cap : qnext ≤ a i := hqnext_le_v.trans hv.2
          have hedge := outsideCriterion_of_gapSecant
            a b C coverOrder r i ha_nonneg hi_pos hi_le_b hC hcoverOrder hordered hr
              (h := h + 1) (by omega) (Nat.succ_le_of_lt hh)
              (by simpa [qnext, q, lam] using hqnext_cap)
          have hedge_valid := hedge.1
          let slope := lam / weight C a coverOrder (h + 1)
          let intercept := lam * ((h : ℝ) - qnext / weight C a coverOrder (h + 1))
          have hweight_gt := coverWeight_gt_excess_before_cutIndex
            (a := a) (b := b) (C := C) (coverOrder := coverOrder) (r := r)
            hordered hr hh
          have hweight_pos : 0 < weight C a coverOrder (h + 1) := hlam_pos.trans hweight_gt
          have hqnext_mem := gapLeft_mem_Icc
            a b C coverOrder r ha_nonneg hcoverOrder hordered hr
              (Nat.succ_le_succ (Nat.zero_le h)) (Nat.succ_le_of_lt hh)
          have hqnext_value := liftingFunction_at_gap_left
            a b C coverOrder r ha_nonneg hC hcoverOrder hordered hr
              (Nat.succ_le_succ (Nat.zero_le h)) (Nat.succ_le_of_lt hh)
          have hline_u : slope * q h + intercept = ((h : ℝ) - 1) * lam := by
            have hsum := partialSum_succ C a coverOrder h
            dsimp [slope, intercept, qnext, q]
            field_simp [ne_of_gt hweight_pos]
            nlinarith
          have hline_next : slope * qnext + intercept = (h : ℝ) * lam := by
            dsimp [slope, intercept]
            field_simp [ne_of_gt hweight_pos]
            ring
          have hL_next := hvalid qnext ⟨hqnext_mem.1, hqnext_cap⟩
          have hE_v : slope * v + intercept ≤
              flow_cover_lifting_function b lam (a ∘ coverOrder) v := by
            simpa [slope, intercept, qnext, q, lam] using hedge_valid v hv
          have hα : α = slope := by
            rw [hqnext_value] at hL_next
            rw [← hv_contact] at hE_v
            rw [hq_value] at hu_contact
            have hq_lt_next : q h < qnext := by
              dsimp [qnext, q]
              rw [partialSum_succ]
              linarith
            have hL_next' : α * qnext + β ≤ (h : ℝ) * lam := by
              simpa [lam] using hL_next
            have hupper : α * (qnext - q h) ≤ lam := by
              calc
                α * (qnext - q h) =
                    (α * qnext + β) - (α * q h + β) := by ring
                _ ≤ (h : ℝ) * lam - ((h : ℝ) - 1) * lam :=
                  sub_le_sub hL_next' (le_of_eq hu_contact.symm)
                _ = lam := by ring
            have hlower : slope * (v - q h) ≤ α * (v - q h) := by
              calc
                slope * (v - q h) =
                    (slope * v + intercept) - (slope * q h + intercept) := by ring
                _ ≤ (α * v + β) - (α * q h + β) :=
                  sub_le_sub hE_v (le_of_eq (hline_u.trans hu_contact.symm).symm)
                _ = α * (v - q h) := by ring
            have hslope_weight : slope * weight C a coverOrder (h + 1) = lam := by
              dsimp [slope]
              field_simp [ne_of_gt hweight_pos]
            have hqdiff : qnext - q h = weight C a coverOrder (h + 1) := by
              dsimp [qnext, q]
              rw [partialSum_succ]
              ring
            have hslope_le : slope ≤ α := by
              nlinarith only [hlower, huv]
            have hα_le : α ≤ slope := by
              rw [hqdiff, ← hslope_weight] at hupper
              nlinarith only [hupper, hweight_pos]
            exact le_antisymm hα_le hslope_le
          have hβ : β = intercept := by
            rw [hα, hq_value] at hu_contact
            nlinarith [hline_u]
          unfold OrderedFlowCover.admissiblePair
          exact Or.inr (Or.inl ⟨h + 1, by omega, Nat.succ_le_of_lt hh,
            by simpa [qnext, q, lam] using hqnext_cap, by simpa [slope, lam] using hα,
            by simpa [intercept, qnext, q, lam] using hβ⟩)
    · -- An interior contact in a gap forces slope one; crossing the right endpoint is impossible.
      have hq_lt_u : q h < u := lt_of_le_of_ne hgap.1 (Ne.symm hu_left)
      have hq_bound := hvalid (q h) ⟨hq_mem.1, hgap.1.trans hu.2⟩
      have hα_ge : 1 ≤ α := by
        rw [hq_value] at hq_bound
        rw [hu_value] at hu_contact
        have hdifference : u - q h ≤ α * (u - q h) := by
          calc
            u - q h =
                (u - partialSum C a coverOrder h + (h : ℝ) * lam) -
                  (((h : ℝ) - 1) * lam) := by
              dsimp [q, lam]
              ring
            _ = (α * u + β) - (((h : ℝ) - 1) * lam) := by rw [hu_contact]
            _ ≤ (α * u + β) - (α * q h + β) :=
              sub_le_sub_left hq_bound _
            _ = α * (u - q h) := by ring
        nlinarith only [hdifference, hq_lt_u]
      by_cases hv_mu : v ≤ partialSum C a coverOrder h
      · have hv_value := liftingFunction_on_closed_gap
          a b C coverOrder r h ha_nonneg hC hcoverOrder hordered hr hh_pos hh hv_b
            ⟨hgap.1.trans (le_of_lt huv), hv_mu⟩
        have hα : α = 1 := by
          rw [hu_value] at hu_contact
          rw [hv_value] at hv_contact
          have hscaled : α * (v - u) = 1 * (v - u) := by
            calc
              α * (v - u) = (α * v + β) - (α * u + β) := by ring
              _ =
                  (v - partialSum C a coverOrder h + (h : ℝ) * lam) -
                    (u - partialSum C a coverOrder h + (h : ℝ) * lam) := by
                rw [hu_contact, hv_contact]
              _ = 1 * (v - u) := by ring
          nlinarith only [hscaled, huv]
        have hβ : β = (h : ℝ) * lam - partialSum C a coverOrder h := by
          rw [hu_value, hα] at hu_contact
          linarith
        have hcap_le := cap_le_prefix_of_gapLine
          a b C coverOrder r h ha_nonneg hC hcoverOrder hordered hr
            hi_pos.le hi_le_b hh (by
              intro z hz
              simpa [hα, hβ, lam] using hvalid z hz)
        unfold OrderedFlowCover.admissiblePair
        exact Or.inr (Or.inr (Or.inl ⟨h, hq_lt_u.trans_le hu.2,
          Or.inr ⟨hh, hcap_le⟩, hα, by simpa [lam] using hβ⟩))
      · have hmu_lt_v : partialSum C a coverOrder h < v := lt_of_not_ge hv_mu
        have hq_le_mu : q h ≤ partialSum C a coverOrder h := by
          dsimp [q, lam]
          linarith
        have hmu_b : partialSum C a coverOrder h ∈ Set.Icc (0 : ℝ) b :=
          ⟨hq_mem.1.trans hq_le_mu, hmu_lt_v.le.trans hv_b.2⟩
        have hmu_value := liftingFunction_on_closed_gap
          a b C coverOrder r h ha_nonneg hC hcoverOrder hordered hr hh_pos hh hmu_b
            ⟨hq_le_mu, le_rfl⟩
        have hmu_bound := hvalid (partialSum C a coverOrder h)
          ⟨hmu_b.1, hmu_lt_v.le.trans hv.2⟩
        have hα_le : α ≤ 1 := by
          rw [hmu_value] at hmu_bound
          rw [hu_value] at hu_contact
          have hmu_bound' :
              α * partialSum C a coverOrder h + β ≤ (h : ℝ) * lam := by
            simpa [lam] using hmu_bound
          have hdifference :
              α * (partialSum C a coverOrder h - u) ≤
                1 * (partialSum C a coverOrder h - u) := by
            calc
              α * (partialSum C a coverOrder h - u) =
                  (α * partialSum C a coverOrder h + β) - (α * u + β) := by ring
              _ ≤ (h : ℝ) * lam - (α * u + β) :=
                sub_le_sub_right hmu_bound' _
              _ = 1 * (partialSum C a coverOrder h - u) := by
                rw [hu_contact]
                ring
          nlinarith only [hdifference, hgap.2]
        have hα : α = 1 := le_antisymm hα_le hα_ge
        have hβ : β = (h : ℝ) * lam - partialSum C a coverOrder h := by
          rw [hu_value, hα] at hu_contact
          linarith
        have hcap_le := cap_le_prefix_of_gapLine
          a b C coverOrder r h ha_nonneg hC hcoverOrder hordered hr
            hi_pos.le hi_le_b hh (by
              intro z hz
              simpa [hα, hβ, lam] using hvalid z hz)
        exfalso
        exact (not_le_of_gt (hmu_lt_v.trans_le hv.2)) hcap_le
  · -- A contact on a constant cell either stays on the initial zero edge or is impossible.
    have hu_lt_qnext : u < q (h + 1) := by simpa [q, lam] using hconstant.2
    have hu_value := flow_cover_lifting_function_eq_constant_on_cover_intervals
      a b C coverOrder r u ha_nonneg hC hcoverOrder hordered hr hu_b hh hconstant
    by_cases hh_zero : h = 0
    · subst h
      have hv_nonneg := liftingFunction_nonneg
        a b C coverOrder r ha_nonneg hC hcoverOrder hordered hr hv_b
      norm_num at hu_value
      rw [hu_value] at hu_contact
      rw [← hv_contact] at hv_nonneg
      have hα_nonneg : 0 ≤ α := by
        nlinarith only [hu_contact, hv_nonneg, huv]
      by_cases hv_q : v < q 1
      · have hv_value := liftingFunction_on_closed_plateau
          a b C coverOrder r 0 ha_nonneg hC hcoverOrder hordered hr (by omega) hv_b
            ⟨hv.1, le_of_lt hv_q⟩
        norm_num at hv_value
        rw [hv_value] at hv_contact
        have hα : α = 0 := by
          nlinarith only [hu_contact, hv_contact, huv]
        have hβ : β = 0 := by
          rw [hα] at hu_contact
          linarith only [hu_contact]
        unfold OrderedFlowCover.admissiblePair
        exact Or.inl ⟨hα, hβ⟩
      · have hq_le : q 1 ≤ v := le_of_not_gt hv_q
        have hq_mem := gapLeft_mem_Icc
          a b C coverOrder r ha_nonneg hcoverOrder hordered hr
            (h := 1) le_rfl (by exact hh)
        have hq_value := liftingFunction_at_gap_left
          a b C coverOrder r ha_nonneg hC hcoverOrder hordered hr
            (h := 1) le_rfl (by exact hh)
        have hq_bound := hvalid (q 1) ⟨hq_mem.1, hq_le.trans hv.2⟩
        norm_num at hq_value
        rw [hq_value] at hq_bound
        have hα_nonpos : α ≤ 0 := by
          have hdifference : α * (q 1 - u) ≤ 0 * (q 1 - u) := by
            calc
              α * (q 1 - u) = (α * q 1 + β) - (α * u + β) := by ring
              _ ≤ 0 - 0 := sub_le_sub hq_bound (le_of_eq hu_contact.symm)
              _ = 0 * (q 1 - u) := by ring
          nlinarith only [hdifference, hu_lt_qnext]
        have hα : α = 0 := le_antisymm hα_nonpos hα_nonneg
        have hβ : β = 0 := by
          rw [hα] at hu_contact
          linarith only [hu_contact]
        unfold OrderedFlowCover.admissiblePair
        exact Or.inl ⟨hα, hβ⟩
    · have hh_pos : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr hh_zero
      have hq_mem := gapLeft_mem_Icc
        a b C coverOrder r ha_nonneg hcoverOrder hordered hr hh_pos (Nat.le_of_lt hh)
      have hq_value := liftingFunction_at_gap_left
        a b C coverOrder r ha_nonneg hC hcoverOrder hordered hr hh_pos (Nat.le_of_lt hh)
      have hq_lt_u : q h < u := by
        dsimp [q, lam]
        linarith [hconstant.1, hlam_pos]
      have hq_bound := hvalid (q h) ⟨hq_mem.1, hq_lt_u.le.trans hu.2⟩
      rw [hu_value] at hu_contact
      rw [hq_value] at hq_bound
      have hα_pos : 0 < α := by
        have hdifference : lam ≤ α * (u - q h) := by
          calc
            lam = (h : ℝ) * lam - ((h : ℝ) - 1) * lam := by ring
            _ = (α * u + β) - ((h : ℝ) - 1) * lam := by rw [hu_contact]
            _ ≤ (α * u + β) - (α * q h + β) :=
              sub_le_sub_left hq_bound _
            _ = α * (u - q h) := by ring
        by_contra hα_not_pos
        have hα_nonpos : α ≤ 0 := le_of_not_gt hα_not_pos
        have hproduct_nonpos := mul_nonpos_of_nonpos_of_nonneg hα_nonpos
          (sub_pos.mpr hq_lt_u).le
        exact (not_lt_of_ge (hdifference.trans hproduct_nonpos)) hlam_pos
      by_cases hv_next : v < q (h + 1)
      · have hv_value := liftingFunction_on_closed_plateau
          a b C coverOrder r h ha_nonneg hC hcoverOrder hordered hr hh hv_b
            ⟨hconstant.1.trans (le_of_lt huv), le_of_lt hv_next⟩
        rw [hv_value] at hv_contact
        have hscaled : α * (v - u) = 0 * (v - u) := by
          calc
            α * (v - u) = (α * v + β) - (α * u + β) := by ring
            _ = 0 * (v - u) := by rw [hu_contact, hv_contact]; ring
        have hα_zero : α = 0 := by nlinarith only [hscaled, huv]
        exfalso
        exact (ne_of_gt hα_pos) hα_zero
      · have hqnext_le : q (h + 1) ≤ v := le_of_not_gt hv_next
        have hqnext_mem := gapLeft_mem_Icc
          a b C coverOrder r ha_nonneg hcoverOrder hordered hr
            (Nat.succ_le_succ (Nat.zero_le h)) (Nat.succ_le_of_lt hh)
        have hqnext_value := liftingFunction_at_gap_left
          a b C coverOrder r ha_nonneg hC hcoverOrder hordered hr
            (Nat.succ_le_succ (Nat.zero_le h)) (Nat.succ_le_of_lt hh)
        have hqnext_bound := hvalid (q (h + 1))
          ⟨hqnext_mem.1, hqnext_le.trans hv.2⟩
        rw [hqnext_value] at hqnext_bound
        have hdifference : α * (q (h + 1) - u) ≤ 0 := by
          calc
            α * (q (h + 1) - u) =
                (α * q (h + 1) + β) - (α * u + β) := by ring
            _ ≤ (h : ℝ) * lam - (h : ℝ) * lam := by
              simpa [lam] using sub_le_sub hqnext_bound (le_of_eq hu_contact.symm)
            _ = 0 := by ring
        exfalso
        exact (not_lt_of_ge hdifference) (mul_pos hα_pos (sub_pos.mpr hu_lt_qnext))

/-- For a positive outside capacity `a i ≤ b`, a coefficient pair belongs to one of the four
admissible families exactly when it gives a capped affine minorant with two distinct contacts. -/
theorem admissiblePair_iff_cappedCriterion
    (a : Fin n → ℝ)
    (b : ℝ)
    (C : Finset (Fin n))
    (coverOrder : Fin C.card ↪ Fin n)
    (r : ℕ)
    (i : Fin n)
    (αᵢ βᵢ : ℝ)
    (ha_nonneg : ∀ j, 0 ≤ a j)
    (hi_pos : 0 < a i)
    (hi_le_b : a i ≤ b)
    (hC : IsFlowCover a b C)
    (hcoverOrder : enumerates C coverOrder)
    (hordered : Antitone fun h : Fin C.card ↦ a (coverOrder h))
    (hr : isCutIndex a C coverOrder (flow_cover_excess a b C) r) :
    OrderedFlowCover.admissiblePair a b C coverOrder r i αᵢ βᵢ ↔
    OneStepLifting.cappedCriterion
        b
        (a i)
        (flow_cover_lifting_function b (flow_cover_excess a b C) (a ∘ coverOrder))
        αᵢ
        βᵢ := by
  -- Normalize the effective interval first; only the affine-support classification remains.
  rw [cappedCriterion_iff_outside_of_le
    a b C coverOrder i αᵢ βᵢ hi_le_b]
  constructor
  · intro hadmissible
    unfold OrderedFlowCover.admissiblePair at hadmissible
    rcases hadmissible with hzero | hnonzero
    · rcases hzero with ⟨rfl, rfl⟩
      -- The initial positive-length plateau supplies the two contacts for the zero family.
      exact
        (cappedCriterion_iff_outside_of_le
          a b C coverOrder i 0 0 hi_le_b).mp
          (cappedCriterion_zero
            a b C coverOrder r ha_nonneg hC hcoverOrder hordered hr i hi_pos)
    · -- The nonzero families correspond to the gap secants and slope-one pieces.
      rcases hnonzero with htwo | hthree | hfour
      · rcases htwo with ⟨h, hh_two, hh_cut, hh_cap, rfl, rfl⟩
        exact outsideCriterion_of_gapSecant
          a b C coverOrder r i ha_nonneg hi_pos hi_le_b hC hcoverOrder hordered hr
            hh_two hh_cut hh_cap
      · rcases hthree with ⟨ell, hleft, hell, rfl, rfl⟩
        exact outsideCriterion_of_gapLine
          a b C coverOrder r i ha_nonneg hi_pos hi_le_b hC hcoverOrder hordered hr
            hleft hell
      · rcases hfour with
          ⟨ell, hell_pos, hell_cut, hmu_lt, hcap_next, rfl, rfl⟩
        exact outsideCriterion_of_endpointSecant
          a b C coverOrder r i ha_nonneg hi_pos hi_le_b hC hcoverOrder hordered hr
            hell_pos hell_cut hmu_lt hcap_next
  · intro hcriterion
    by_cases hzero : αᵢ = 0 ∧ βᵢ = 0
    · unfold OrderedFlowCover.admissiblePair
      exact Or.inl hzero
    · -- Order the two contacts, then classify the first one by the profile partition.
      rcases hcriterion with ⟨hvalid, y', hy', y'', hy'', hne, hy'Contact, hy''Contact⟩
      rcases lt_or_gt_of_ne hne with hylt | hygt
      · exact admissiblePair_of_contacts
          a b C coverOrder r i αᵢ βᵢ y' y'' ha_nonneg hi_pos hi_le_b hC hcoverOrder
            hordered hr hvalid hy' hy'' hylt hy'Contact hy''Contact
      · exact admissiblePair_of_contacts
          a b C coverOrder r i αᵢ βᵢ y'' y' ha_nonneg hi_pos hi_le_b hC hcoverOrder
            hordered hr hvalid hy'' hy' hygt hy''Contact hy'Contact

end OrderedFlowCover
