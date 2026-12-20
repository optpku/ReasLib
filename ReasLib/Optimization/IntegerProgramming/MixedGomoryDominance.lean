/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.ConformalKernel
public import ReasLib.Optimization.IntegerProgramming.MixedGomoryCut

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dominance of mixed Gomory cuts

For an integral mixed constraint system, cut dominance is defined by comparing
the cuts as functions of the nonnegative slack variables. Subtracting a
nonzero conformal integral kernel step gives a strictly dominating cut. For
an undominated cut, the resulting bound on each row multiplier is the maximum
of one and the absolute values of the square subdeterminants of the continuous
constraint block.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 5.1.2.
-/

open scoped Matrix

public section

variable {m nI nC : ℕ}

/-- Both blocks of the displayed mixed constraint matrix and its right-hand side have
integer entries. Integrality constrains the displayed row scaling of the system. -/
@[expose] def IsIntegralMixedConstraintPresentation
    (A_I : Matrix (Fin m) (Fin nI) ℝ)
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (b : Fin m → ℝ) : Prop :=
  (∀ i : Fin m, ∀ j : Fin nI, ∃ z : ℤ, A_I i j = (z : ℝ)) ∧
    (∀ i : Fin m, ∀ j : Fin nC, ∃ z : ℤ, A_C i j = (z : ℝ)) ∧
    ∀ i : Fin m, ∃ z : ℤ, b i = (z : ℝ)

namespace IsIntegralMixedConstraintPresentation

/-- `IsIntegralMixedConstraintPresentation A_I A_C b` unpacks to integrality of the integer block,
the continuous block, and the right-hand side of the displayed matrix presentation. -/
theorem iff
    (A_I : Matrix (Fin m) (Fin nI) ℝ)
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (b : Fin m → ℝ) :
    IsIntegralMixedConstraintPresentation A_I A_C b ↔
      (∀ i : Fin m, ∀ j : Fin nI, ∃ z : ℤ, A_I i j = (z : ℝ)) ∧
        (∀ i : Fin m, ∀ j : Fin nC, ∃ z : ℤ, A_C i j = (z : ℝ)) ∧
        ∀ i : Fin m, ∃ z : ℤ, b i = (z : ℝ) :=
  Iff.rfl

/-- In an integral mixed constraint presentation, each coefficient of the integer block is an
integer. -/
theorem exists_int_A_I
    {A_I : Matrix (Fin m) (Fin nI) ℝ}
    {A_C : Matrix (Fin m) (Fin nC) ℝ}
    {b : Fin m → ℝ}
    (hInt : IsIntegralMixedConstraintPresentation A_I A_C b)
    (i : Fin m)
    (j : Fin nI) :
    ∃ z : ℤ, A_I i j = (z : ℝ) :=
  hInt.1 i j

/-- In an integral mixed constraint presentation, each coefficient of the continuous block is an
integer. -/
theorem exists_int_A_C
    {A_I : Matrix (Fin m) (Fin nI) ℝ}
    {A_C : Matrix (Fin m) (Fin nC) ℝ}
    {b : Fin m → ℝ}
    (hInt : IsIntegralMixedConstraintPresentation A_I A_C b)
    (i : Fin m)
    (j : Fin nC) :
    ∃ z : ℤ, A_C i j = (z : ℝ) :=
  hInt.2.1 i j

/-- In an integral mixed constraint presentation, each right-hand-side entry is an integer. -/
theorem exists_int_b
    {A_I : Matrix (Fin m) (Fin nI) ℝ}
    {A_C : Matrix (Fin m) (Fin nC) ℝ}
    {b : Fin m → ℝ}
    (hInt : IsIntegralMixedConstraintPresentation A_I A_C b)
    (i : Fin m) :
    ∃ z : ℤ, b i = (z : ℝ) :=
  hInt.2.2 i

end IsIntegralMixedConstraintPresentation

/-- The split-cut slack value weights the nonnegative slack vector `r` by the positive
and negative parts of the multiplier `u`, normalized by the fractional part of `u ⬝ᵥ b`
and its complement, respectively. -/
noncomputable abbrev split_cut_slack_value
    (u : Fin m → ℝ)
    (b : Fin m → ℝ)
    (r : Fin m → ℝ) : ℝ :=
  row_multiplier_pos u ⬝ᵥ r / Int.fract (u ⬝ᵥ b) +
    row_multiplier_neg u ⬝ᵥ r / (1 - Int.fract (u ⬝ᵥ b))

/-- `mixed_gomory_fractional_cut_value A_I A_C b u xy` is the mixed-point realization of the
slack-form expression `split_cut_slack_value`. -/
private theorem mixed_gomory_fractional_cut_value_eq_split_cut_slack_value
    (A_I : Matrix (Fin m) (Fin nI) ℝ)
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (b : Fin m → ℝ)
    (u : Fin m → ℝ)
    (xy : MixedRealPoint nI nC) :
    mixed_gomory_fractional_cut_value A_I A_C b u xy =
      split_cut_slack_value u b (b - (A_I *ᵥ xy.1 + A_C *ᵥ xy.2)) := by
  rw [split_cut_slack_value, mixed_gomory_fractional_cut_value_eq]

/-- The slack vector of a feasible mixed point belongs to the nonnegative orthant. -/
private theorem slack_mem_nonnegativeOrthant_of_mem_real_mixed_polyhedron
    (A_I : Matrix (Fin m) (Fin nI) ℝ)
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (b : Fin m → ℝ)
    {xy : MixedRealPoint nI nC}
    (hxy : xy ∈ real_mixed_polyhedron A_I A_C b) :
    b - (A_I *ᵥ xy.1 + A_C *ᵥ xy.2) ∈ Set.Ici (0 : Fin m → ℝ) := by
  rw [Set.mem_Ici]
  intro i
  exact sub_nonneg.mpr ((mem_real_mixed_polyhedron_iff.mp hxy) i)

/-- The mixed Gomory fractional-cut multiplier `v` strictly dominates `u` when its cut
value is at most that of `u` on every nonnegative slack vector and strictly smaller on
some such vector. -/
@[expose] def SplitCutStrictlyDominates
    (A_I : Matrix (Fin m) (Fin nI) ℝ)
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (b : Fin m → ℝ)
    (v u : Fin m → ℝ) : Prop :=
  IsMixedGomoryFractionalCutMultiplier A_I A_C b v ∧
    (∀ r ∈ Set.Ici (0 : Fin m → ℝ),
      split_cut_slack_value v b r ≤ split_cut_slack_value u b r) ∧
    ∃ r ∈ Set.Ici (0 : Fin m → ℝ),
      split_cut_slack_value v b r < split_cut_slack_value u b r

namespace SplitCutStrictlyDominates

/-- `SplitCutStrictlyDominates A_I A_C b v u` is exactly the conjunction of validity of the
dominating cut, pointwise dominance on the nonnegative orthant of slack vectors, and strictness at
one such slack vector. -/
theorem iff
    (A_I : Matrix (Fin m) (Fin nI) ℝ)
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (b : Fin m → ℝ)
    (v u : Fin m → ℝ) :
    SplitCutStrictlyDominates A_I A_C b v u ↔
      IsMixedGomoryFractionalCutMultiplier A_I A_C b v ∧
        (∀ r ∈ Set.Ici (0 : Fin m → ℝ),
          split_cut_slack_value v b r ≤ split_cut_slack_value u b r) ∧
        ∃ r ∈ Set.Ici (0 : Fin m → ℝ),
          split_cut_slack_value v b r < split_cut_slack_value u b r :=
  Iff.rfl

/-- The multiplier of a strictly dominating split cut satisfies the mixed Gomory multiplier conditions. -/
theorem isMixedGomoryFractionalCutMultiplier
    {A_I : Matrix (Fin m) (Fin nI) ℝ}
    {A_C : Matrix (Fin m) (Fin nC) ℝ}
    {b : Fin m → ℝ}
    {v u : Fin m → ℝ}
    (hdom : SplitCutStrictlyDominates A_I A_C b v u) :
    IsMixedGomoryFractionalCutMultiplier A_I A_C b v :=
  hdom.1

/-- Strict domination gives the pointwise slack inequality on the nonnegative orthant. -/
theorem split_cut_slack_value_le
    {A_I : Matrix (Fin m) (Fin nI) ℝ}
    {A_C : Matrix (Fin m) (Fin nC) ℝ}
    {b : Fin m → ℝ}
    {v u : Fin m → ℝ}
    (hdom : SplitCutStrictlyDominates A_I A_C b v u)
    (r : Fin m → ℝ)
    (hr : r ∈ Set.Ici (0 : Fin m → ℝ)) :
    split_cut_slack_value v b r ≤ split_cut_slack_value u b r :=
  hdom.2.1 r hr

/-- Strict domination is witnessed by a nonnegative slack vector where the dominating cut value is
strictly smaller. -/
theorem exists_lt_split_cut_slack_value
    {A_I : Matrix (Fin m) (Fin nI) ℝ}
    {A_C : Matrix (Fin m) (Fin nC) ℝ}
    {b : Fin m → ℝ}
    {v u : Fin m → ℝ}
    (hdom : SplitCutStrictlyDominates A_I A_C b v u) :
    ∃ r ∈ Set.Ici (0 : Fin m → ℝ),
      split_cut_slack_value v b r < split_cut_slack_value u b r :=
  hdom.2.2

/-- Slack-form strict domination implies the ambient pointwise cut inequality on every feasible
mixed point through evaluation at its nonnegative slack vector. -/
theorem mixed_gomory_fractional_cut_value_le
    {A_I : Matrix (Fin m) (Fin nI) ℝ}
    {A_C : Matrix (Fin m) (Fin nC) ℝ}
    {b : Fin m → ℝ}
    {v u : Fin m → ℝ}
    (hdom : SplitCutStrictlyDominates A_I A_C b v u)
    {xy : MixedRealPoint nI nC}
    (hxy : xy ∈ real_mixed_polyhedron A_I A_C b) :
    mixed_gomory_fractional_cut_value A_I A_C b v xy ≤
      mixed_gomory_fractional_cut_value A_I A_C b u xy := by
  have hslack :
      b - (A_I *ᵥ xy.1 + A_C *ᵥ xy.2) ∈ Set.Ici (0 : Fin m → ℝ) :=
    slack_mem_nonnegativeOrthant_of_mem_real_mixed_polyhedron A_I A_C b hxy
  rw [mixed_gomory_fractional_cut_value_eq_split_cut_slack_value,
    mixed_gomory_fractional_cut_value_eq_split_cut_slack_value]
  exact hdom.split_cut_slack_value_le _ hslack

end SplitCutStrictlyDominates

/-- A split cut in an integral mixed constraint presentation is undominated when no
competing multiplier strictly dominates it on the nonnegative slack orthant. -/
@[expose] def SplitCutIsUndominated
    (A_I : Matrix (Fin m) (Fin nI) ℝ)
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (b : Fin m → ℝ)
    (hInt : IsIntegralMixedConstraintPresentation A_I A_C b)
    (u : Fin m → ℝ) : Prop :=
  let _ : IsIntegralMixedConstraintPresentation A_I A_C b := hInt
  ∀ v : Fin m → ℝ, ¬ SplitCutStrictlyDominates A_I A_C b v u

namespace SplitCutIsUndominated

/-- `SplitCutIsUndominated A_I A_C b hInt u` means that no split cut strictly dominates the one
generated by `u` in the displayed integral matrix presentation. -/
theorem iff
    (A_I : Matrix (Fin m) (Fin nI) ℝ)
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (b : Fin m → ℝ)
    (hInt : IsIntegralMixedConstraintPresentation A_I A_C b)
    (u : Fin m → ℝ) :
    SplitCutIsUndominated A_I A_C b hInt u ↔
      ∀ v : Fin m → ℝ, ¬ SplitCutStrictlyDominates A_I A_C b v u :=
  Iff.rfl

/-- An undominated split cut admits no strictly dominating cut. -/
theorem not_strictly_dominates
    {A_I : Matrix (Fin m) (Fin nI) ℝ}
    {A_C : Matrix (Fin m) (Fin nC) ℝ}
    {b : Fin m → ℝ}
    {hInt : IsIntegralMixedConstraintPresentation A_I A_C b}
    {u v : Fin m → ℝ}
    (hundom : SplitCutIsUndominated A_I A_C b hInt u) :
    ¬ SplitCutStrictlyDominates A_I A_C b v u :=
  hundom v

/-- An undominated split cut is equivalently characterized by the absence of a strictly
dominating witness. -/
theorem not_exists_strictly_dominates
    {A_I : Matrix (Fin m) (Fin nI) ℝ}
    {A_C : Matrix (Fin m) (Fin nC) ℝ}
    {b : Fin m → ℝ}
    {hInt : IsIntegralMixedConstraintPresentation A_I A_C b}
    {u : Fin m → ℝ}
    (hundom : SplitCutIsUndominated A_I A_C b hInt u) :
    ¬ ∃ v : Fin m → ℝ, SplitCutStrictlyDominates A_I A_C b v u := by
  rintro ⟨v, hdom⟩
  exact hundom.not_strictly_dominates hdom

end SplitCutIsUndominated

/-- An integral kernel shift preserves the mixed multiplier conditions and the
fractional part of its right-hand-side pairing. -/
private theorem mixedMultiplier_sub_integralKernel
    (A_I : Matrix (Fin m) (Fin nI) ℝ)
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (b : Fin m → ℝ)
    (u : Fin m → ℝ)
    (hInt : IsIntegralMixedConstraintPresentation A_I A_C b)
    (hu : IsMixedGomoryFractionalCutMultiplier A_I A_C b u)
    (z : Fin m → ℤ)
    (hzKernel : (fun i ↦ (z i : ℝ)) ᵥ* A_C = 0) :
    IsMixedGomoryFractionalCutMultiplier A_I A_C b (u - fun i ↦ (z i : ℝ)) ∧
      Int.fract ((u - fun i ↦ (z i : ℝ)) ⬝ᵥ b) = Int.fract (u ⬝ᵥ b) := by
  classical
  choose A_I_int hA_I_int using hInt.1
  choose b_int hb_int using hInt.2.2
  have hzA_I :
      ∀ j : Fin nI, ∃ q : ℤ, ((fun i ↦ (z i : ℝ)) ᵥ* A_I) j = (q : ℝ) := by
    intro j
    refine ⟨∑ i, z i * A_I_int i j, ?_⟩
    -- Entrywise integrality turns the finite row combination into an integer cast.
    simp [Matrix.vecMul, dotProduct, hA_I_int]
  have hzb : ∃ q : ℤ, (fun i ↦ (z i : ℝ)) ⬝ᵥ b = (q : ℝ) := by
    refine ⟨∑ i, z i * b_int i, ?_⟩
    -- The same finite-sum calculation applies to the integral right-hand side.
    simp [dotProduct, hb_int]
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro j
      rcases hu.1 j with ⟨p, hp⟩
      rcases hzA_I j with ⟨q, hq⟩
      refine ⟨p - q, ?_⟩
      -- Subtract the two integer-valued row products.
      rw [Matrix.sub_vecMul]
      simp only [Pi.sub_apply]
      rw [hp, hq]
      norm_num
    · -- Both summands annihilate the continuous block.
      rw [Matrix.sub_vecMul, hu.2.1, hzKernel, sub_zero]
    · rintro ⟨p, hp⟩
      rcases hzb with ⟨q, hq⟩
      apply hu.2.2
      refine ⟨p + q, ?_⟩
      calc
        u ⬝ᵥ b = (u - fun i ↦ (z i : ℝ)) ⬝ᵥ b +
            (fun i ↦ (z i : ℝ)) ⬝ᵥ b := by
              rw [sub_dotProduct]
              ring
        _ = (p : ℝ) + (q : ℝ) := by rw [hp, hq]
        _ = ((p + q : ℤ) : ℝ) := by norm_num
  · rcases hzb with ⟨q, hq⟩
    -- Fractional parts agree because the two scalar products differ by an integer.
    refine (Int.fract_eq_fract).2 ⟨-q, ?_⟩
    rw [sub_dotProduct, hq]
    norm_num

/-- Subtracting a conformal summand with a conformal remainder weakly decreases
both the positive and negative parts of the multiplier. -/
private theorem rowMultiplierParts_sub_le_of_signCompatible
    (u z : Fin m → ℝ)
    (hzSign : ∀ i : Fin m, (0 ≤ u i → 0 ≤ z i) ∧ (u i ≤ 0 → z i ≤ 0))
    (hremSign : ∀ i : Fin m,
      (0 ≤ u i → 0 ≤ (u - z) i) ∧ (u i ≤ 0 → (u - z) i ≤ 0)) :
    row_multiplier_pos (u - z) ≤ row_multiplier_pos u ∧
      row_multiplier_neg (u - z) ≤ row_multiplier_neg u := by
  constructor
  · intro i
    by_cases hui : 0 ≤ u i
    · have hzi : 0 ≤ z i := (hzSign i).1 hui
      have hremi : 0 ≤ (u - z) i := (hremSign i).1 hui
      rw [row_multiplier_pos, row_multiplier_pos, max_eq_left hremi, max_eq_left hui]
      simp only [Pi.sub_apply]
      exact sub_le_self _ hzi
    · have hui_nonpos : u i ≤ 0 := le_of_not_ge hui
      have hremi : (u - z) i ≤ 0 := (hremSign i).2 hui_nonpos
      rw [row_multiplier_pos, row_multiplier_pos, max_eq_right hremi, max_eq_right hui_nonpos]
  · intro i
    by_cases hui : 0 ≤ u i
    · have hremi : 0 ≤ (u - z) i := (hremSign i).1 hui
      have hneg_u : -u i ≤ 0 := neg_nonpos.mpr hui
      have hneg_rem : -(u - z) i ≤ 0 := neg_nonpos.mpr hremi
      rw [row_multiplier_neg, row_multiplier_neg, max_eq_right hneg_rem, max_eq_right hneg_u]
    · have hui_nonpos : u i ≤ 0 := le_of_not_ge hui
      have hzi : z i ≤ 0 := (hzSign i).2 hui_nonpos
      have hremi : (u - z) i ≤ 0 := (hremSign i).2 hui_nonpos
      have hneg_u : 0 ≤ -u i := neg_nonneg.mpr hui_nonpos
      have hneg_rem : 0 ≤ -(u - z) i := neg_nonneg.mpr hremi
      rw [row_multiplier_neg, row_multiplier_neg, max_eq_left hneg_rem, max_eq_left hneg_u]
      simp only [Pi.sub_apply]
      linarith

/-- Subtracting a nonzero conformal integral kernel step gives a strictly
dominating split cut. -/
private theorem splitCutStrictlyDominates_sub_integralKernel
    (A_I : Matrix (Fin m) (Fin nI) ℝ)
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (b : Fin m → ℝ)
    (u : Fin m → ℝ)
    (hInt : IsIntegralMixedConstraintPresentation A_I A_C b)
    (hu : IsMixedGomoryFractionalCutMultiplier A_I A_C b u)
    (z : Fin m → ℤ)
    (hz_ne : z ≠ 0)
    (hz_mem : (fun i ↦ (z i : ℝ)) ∈ Matrix.signCompatibleKernelCone A_C u)
    (hrem_mem : (u - fun i ↦ (z i : ℝ)) ∈ Matrix.signCompatibleKernelCone A_C u) :
    SplitCutStrictlyDominates A_I A_C b (u - fun i ↦ (z i : ℝ)) u := by
  let zR : Fin m → ℝ := fun i ↦ (z i : ℝ)
  have htransport := mixedMultiplier_sub_integralKernel A_I A_C b u hInt hu z hz_mem.1
  have hparts := rowMultiplierParts_sub_le_of_signCompatible u zR hz_mem.2 hrem_mem.2
  have hf_pos : 0 < Int.fract (u ⬝ᵥ b) := by
    have hnot_mem : u ⬝ᵥ b ∉ Set.range (Int.cast : ℤ → ℝ) := by
      simpa [Set.mem_range, eq_comm] using hu.2.2
    exact lt_of_le_of_ne (Int.fract_nonneg _)
      (Ne.symm ((Int.fract_ne_zero_iff).2 hnot_mem))
  have hone_sub_pos : 0 < 1 - Int.fract (u ⬝ᵥ b) := by
    linarith [Int.fract_lt_one (u ⬝ᵥ b)]
  refine (SplitCutStrictlyDominates.iff A_I A_C b _ _).2 ⟨htransport.1, ?_, ?_⟩
  · intro r hr
    have hr_nonneg : 0 ≤ r := by
      simpa [Set.mem_Ici] using hr
    have hpos_dot : row_multiplier_pos (u - zR) ⬝ᵥ r ≤ row_multiplier_pos u ⬝ᵥ r :=
      dotProduct_le_dotProduct_of_nonneg_right hparts.1 hr_nonneg
    have hneg_dot : row_multiplier_neg (u - zR) ⬝ᵥ r ≤ row_multiplier_neg u ⬝ᵥ r :=
      dotProduct_le_dotProduct_of_nonneg_right hparts.2 hr_nonneg
    -- Equal fractional parts leave only monotonicity of the two nonnegative-part numerators.
    dsimp [split_cut_slack_value]
    rw [htransport.2]
    exact add_le_add (div_le_div_of_nonneg_right hpos_dot hf_pos.le)
      (div_le_div_of_nonneg_right hneg_dot hone_sub_pos.le)
  · have hzR_ne : zR ≠ 0 := by
      intro hzR_zero
      apply hz_ne
      ext i
      have hi_cast : (z i : ℝ) = 0 := by
        simpa [zR] using congrFun hzR_zero i
      exact_mod_cast hi_cast
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hzR_ne
    have hzi : zR i ≠ 0 := by
      simpa using hi
    refine ⟨Pi.single i 1, ?_, ?_⟩
    · -- A coordinate unit vector is a nonnegative slack vector.
      rw [Set.mem_Ici]
      intro j
      by_cases hji : j = i
      · subst j
        simp
      · simp [Pi.single_eq_of_ne hji]
    · have hfract : Int.fract ((u - zR) ⬝ᵥ b) = Int.fract (u ⬝ᵥ b) := by
        simpa [zR] using htransport.2
      by_cases hui : 0 ≤ u i
      · have hzi_nonneg : 0 ≤ zR i := (hz_mem.2 i).1 hui
        have hzi_pos : 0 < zR i := lt_of_le_of_ne hzi_nonneg (Ne.symm hzi)
        have hrem_nonneg : 0 ≤ (u - zR) i := (hrem_mem.2 i).1 hui
        have hpos_strict : row_multiplier_pos (u - zR) i < row_multiplier_pos u i := by
          rw [row_multiplier_pos, row_multiplier_pos, max_eq_left hrem_nonneg, max_eq_left hui]
          simp only [Pi.sub_apply]
          linarith
        have hneg_eq : row_multiplier_neg (u - zR) i = row_multiplier_neg u i := by
          have hneg_u : -u i ≤ 0 := neg_nonpos.mpr hui
          have hneg_rem : -(u - zR) i ≤ 0 := neg_nonpos.mpr hrem_nonneg
          rw [row_multiplier_neg, row_multiplier_neg, max_eq_right hneg_rem, max_eq_right hneg_u]
        have hpos_div := div_lt_div_of_pos_right hpos_strict hf_pos
        have hneg_div :=
          congrArg (fun x : ℝ ↦ x / (1 - Int.fract (u ⬝ᵥ b))) hneg_eq
        dsimp [split_cut_slack_value]
        rw [hfract]
        simp only [dotProduct_single, mul_one]
        exact add_lt_add_of_lt_of_le hpos_div (le_of_eq hneg_div)
      · have hui_nonpos : u i ≤ 0 := le_of_not_ge hui
        have hzi_nonpos : zR i ≤ 0 := (hz_mem.2 i).2 hui_nonpos
        have hzi_neg : zR i < 0 := lt_of_le_of_ne hzi_nonpos hzi
        have hrem_nonpos : (u - zR) i ≤ 0 := (hrem_mem.2 i).2 hui_nonpos
        have hpos_eq : row_multiplier_pos (u - zR) i = row_multiplier_pos u i := by
          rw [row_multiplier_pos, row_multiplier_pos, max_eq_right hrem_nonpos,
            max_eq_right hui_nonpos]
        have hneg_strict : row_multiplier_neg (u - zR) i < row_multiplier_neg u i := by
          have hneg_u : 0 ≤ -u i := neg_nonneg.mpr hui_nonpos
          have hneg_rem : 0 ≤ -(u - zR) i := neg_nonneg.mpr hrem_nonpos
          rw [row_multiplier_neg, row_multiplier_neg, max_eq_left hneg_rem, max_eq_left hneg_u]
          simp only [Pi.sub_apply]
          linarith
        have hpos_div :=
          congrArg (fun x : ℝ ↦ x / Int.fract (u ⬝ᵥ b)) hpos_eq
        have hneg_div := div_lt_div_of_pos_right hneg_strict hone_sub_pos
        dsimp [split_cut_slack_value]
        rw [hfract]
        simp only [dotProduct_single, mul_one]
        exact add_lt_add_of_le_of_lt (le_of_eq hpos_div) hneg_div

/-- If no multiplier strictly dominates a mixed Gomory fractional cut for an integral
presentation, each multiplier coordinate has magnitude at most `m * Δ`. -/
private theorem abs_row_multiplier_le_of_no_strict_slack_domination
    (A_I : Matrix (Fin m) (Fin nI) ℝ)
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (b : Fin m → ℝ)
    (Δ : ℝ)
    (u : Fin m → ℝ)
    (hInt : IsIntegralMixedConstraintPresentation A_I A_C b)
    (hΔ : IsLargestAbsSubdeterminantBound A_C Δ)
    (hu : IsMixedGomoryFractionalCutMultiplier A_I A_C b u)
    (hundom : ∀ v : Fin m → ℝ,
      ¬ SplitCutStrictlyDominates A_I A_C b v u) :
    ∀ i : Fin m, |u i| ≤ (m : ℝ) * Δ := by
  intro i
  by_contra hi
  have hi_strict : (m : ℝ) * Δ < |u i| := lt_of_not_ge hi
  obtain ⟨z, hz_ne, hz_mem, hrem_mem⟩ :=
    Matrix.existsIntegralKernelSplitOfCoordinateExceeds A_C u hInt.2.1 hΔ hu.2.1 i hi_strict
  -- The conformal integral split produces exactly the forbidden dominating multiplier.
  exact hundom (u - fun j ↦ (z j : ℝ))
    (splitCutStrictlyDominates_sub_integralKernel
      A_I A_C b u hInt hu z hz_ne hz_mem hrem_mem)

/-- For an integral mixed constraint presentation, an undominated mixed Gomory fractional
cut has multiplier coordinates of magnitude at most the number of rows times the
largest absolute square subdeterminant bound of the continuous block. -/
theorem abs_row_multiplier_le_of_undominated_split_cut_of_multiplier
    (A_I : Matrix (Fin m) (Fin nI) ℝ)
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (b : Fin m → ℝ)
    (Δ : ℝ)
    (u : Fin m → ℝ)
    (hInt : IsIntegralMixedConstraintPresentation A_I A_C b)
    (hΔ : IsLargestAbsSubdeterminantBound A_C Δ)
    (hu : IsMixedGomoryFractionalCutMultiplier A_I A_C b u)
    (hundom : SplitCutIsUndominated A_I A_C b hInt u) :
    ∀ i : Fin m, |u i| ≤ (m : ℝ) * Δ := by
  exact abs_row_multiplier_le_of_no_strict_slack_domination
    A_I A_C b Δ u hInt hΔ hu ((SplitCutIsUndominated.iff A_I A_C b hInt u).mp hundom)

/-- Let `Δ` be the largest among `1` and the absolute values of the square subdeterminants
of the continuous block `A_C`. For an integral mixed constraint presentation, a multiplier
that is integral on `A_I`, annihilates `A_C`, and pairs nonintegrally with `b` has
`|u i| ≤ m * Δ` for every coordinate if its split cut is undominated. -/
theorem abs_row_multiplier_le_of_undominated_split_cut
    (A_I : Matrix (Fin m) (Fin nI) ℝ)
    (A_C : Matrix (Fin m) (Fin nC) ℝ)
    (b : Fin m → ℝ)
    (Δ : ℝ)
    (u : Fin m → ℝ)
    (hInt : IsIntegralMixedConstraintPresentation A_I A_C b)
    (hΔ : IsLargestAbsSubdeterminantBound A_C Δ)
    (hA_I : ∀ j : Fin nI, ∃ z : ℤ, (u ᵥ* A_I) j = (z : ℝ))
    (hA_C : u ᵥ* A_C = 0)
    (hub_nonint : ¬ ∃ z : ℤ, u ⬝ᵥ b = (z : ℝ))
    (hundom : SplitCutIsUndominated A_I A_C b hInt u) :
    ∀ i : Fin m, |u i| ≤ (m : ℝ) * Δ :=
  abs_row_multiplier_le_of_undominated_split_cut_of_multiplier
    A_I A_C b Δ u hInt hΔ ⟨hA_I, hA_C, hub_nonint⟩ hundom
