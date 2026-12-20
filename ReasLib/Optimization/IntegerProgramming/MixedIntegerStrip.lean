/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Operations

/-!
# The scalar mixed-integer rounding inequality

The mixed-integer strip consists of pairs with an integer first coordinate
and a nonnegative real second coordinate, subject to an upper bound on
their difference. Every point in the strip satisfies the scalar
mixed-integer rounding cut. When the integer coordinate exceeds the floor
of the bound, the gap is at least one, which supplies the strengthened
lower bound on the continuous coordinate.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 1.4.
-/

public section

namespace ReasLib.Optimization.IntegerProgramming

/-- For `β : ℝ`, the mixed-integer strip consists of pairs whose first coordinate
is an integer, whose second coordinate is nonnegative, and which satisfy
`x - y ≤ β`. -/
def mixedIntegerStrip (β : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.range (Int.cast : ℤ → ℝ)} ∩
    {p | 0 ≤ p.2} ∩
    {p | p.1 - p.2 ≤ β}

/-- Membership in `mixedIntegerStrip β` is equivalent to integrality of the first
coordinate, nonnegativity of the second coordinate, and the defining inequality. -/
theorem mem_mixedIntegerStrip_iff
    {β : ℝ} {p : ℝ × ℝ} :
    p ∈ mixedIntegerStrip β ↔
      p.1 ∈ Set.range (Int.cast : ℤ → ℝ) ∧
        0 ≤ p.2 ∧
        p.1 - p.2 ≤ β := by
  simp only [mixedIntegerStrip, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]

/-- An integer-real pair belongs to `mixedIntegerStrip β` exactly when its real
second coordinate is nonnegative and the defining inequality holds. -/
theorem intPair_mem_mixedIntegerStrip_iff
    {β : ℝ} {x : ℤ} {y : ℝ} :
    ((x : ℝ), y) ∈ mixedIntegerStrip β ↔
      0 ≤ y ∧
        (x : ℝ) - y ≤ β := by
  rw [mem_mixedIntegerStrip_iff]
  constructor
  · intro h
    rcases h with ⟨_, hy, hineq⟩
    exact ⟨hy, hineq⟩
  · intro h
    rcases h with ⟨hy, hineq⟩
    exact ⟨Set.mem_range_self x, hy, hineq⟩

private lemma integerGap_mul_oneSubFract_le
    (β : ℝ) (z : ℤ) (y : ℝ)
    (hy : 0 ≤ y)
    (hzy : (z : ℝ) - y ≤ β) :
    ((z : ℝ) - (⌊ β ⌋ : ℝ)) * (1 - Int.fract β) ≤ y := by
  have hden_pos : 0 < 1 - Int.fract β := by
    linarith [Int.fract_lt_one β]
  by_cases hz : z ≤ ⌊ β ⌋
  · have hz_real : (z : ℝ) ≤ (⌊ β ⌋ : ℝ) := by
      exact_mod_cast hz
    have hgap_nonpos : (z : ℝ) - (⌊ β ⌋ : ℝ) ≤ 0 := by
      linarith
    have hscaled_nonpos :
        ((z : ℝ) - (⌊ β ⌋ : ℝ)) * (1 - Int.fract β) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hgap_nonpos hden_pos.le
    exact hscaled_nonpos.trans hy
  · have hgap_one : (1 : ℝ) ≤ (z : ℝ) - (⌊ β ⌋ : ℝ) := by
      have hfloor_succ : ⌊ β ⌋ + 1 ≤ z :=
        Int.add_one_le_iff.mpr (lt_of_not_ge hz)
      have hfloor_succ_real : (⌊ β ⌋ : ℝ) + 1 ≤ (z : ℝ) := by
        exact_mod_cast hfloor_succ
      linarith
    have hfract_product_nonneg :
        0 ≤ Int.fract β * ((z : ℝ) - (⌊ β ⌋ : ℝ) - 1) :=
      mul_nonneg (Int.fract_nonneg β) (sub_nonneg.mpr hgap_one)
    nlinarith [Int.floor_add_fract β]

/-- Every point of the mixed-integer strip satisfies its scalar
mixed-integer-rounding cut. -/
theorem mixedIntegerStrip_cut_validOn
    (β : ℝ) {p : ℝ × ℝ}
    (hp : p ∈ mixedIntegerStrip β) :
    p.1 - p.2 / (1 - Int.fract β) ≤ (⌊ β ⌋ : ℝ) := by
  simp only [mixedIntegerStrip, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc] at hp
  rcases hp with ⟨⟨z, hz⟩, hy, hzy⟩
  rw [← hz] at hzy ⊢
  have hden_pos : 0 < 1 - Int.fract β := by
    linarith [Int.fract_lt_one β]
  have hscaled := integerGap_mul_oneSubFract_le β z p.2 hy hzy
  have hgap_div :
      (z : ℝ) - (⌊ β ⌋ : ℝ) ≤ p.2 / (1 - Int.fract β) :=
    (le_div_iff₀ hden_pos).mpr hscaled
  linarith

/-- A property valid on `mixedIntegerStrip β` holds at every pair with integer
first coordinate `x` and nonnegative real second coordinate `y` satisfying
`x - y ≤ β`. -/
private lemma mixedIntegerStrip_property_of_integerPair
    {β : ℝ} {P : ℝ × ℝ → Prop} {x : ℤ} {y : ℝ}
    (hvalid : ∀ p ∈ mixedIntegerStrip β, P p)
    (hy : 0 ≤ y)
    (hxy : (x : ℝ) - y ≤ β) :
    P ((x : ℝ), y) := by
  refine hvalid ((x : ℝ), y) ?_
  exact intPair_mem_mixedIntegerStrip_iff.mpr ⟨hy, hxy⟩

/-- For an integer `x` and a nonnegative real `y` satisfying `x - y ≤ β`,
the mixed-integer rounding cut `x - y / (1 - Int.fract β) ≤ ⌊β⌋` is valid. -/
theorem mixedIntegerStrip_cut_valid
    (β : ℝ) {x : ℤ} {y : ℝ}
    (hy : 0 ≤ y)
    (hxy : (x : ℝ) - y ≤ β) :
    (x : ℝ) - y / (1 - Int.fract β) ≤ (⌊β⌋ : ℝ) := by
  refine mixedIntegerStrip_property_of_integerPair (P := fun p ↦
    p.1 - p.2 / (1 - Int.fract β) ≤ (⌊β⌋ : ℝ)) ?_ hy hxy
  intro p hp
  exact mixedIntegerStrip_cut_validOn β hp

end ReasLib.Optimization.IntegerProgramming

end
