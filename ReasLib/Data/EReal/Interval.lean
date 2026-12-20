/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Basic

/-!
# Real traces of closed extended-real intervals

The real trace of a closed interval in `EReal` is its preimage under the
embedding of `ℝ`. For intervals with finite endpoints, equality of nonempty
real traces forces equality of both endpoints. Inclusion of traces, with
the inner trace nonempty, places both inner endpoints between the outer
endpoints.
-/

public section

namespace EReal

/-- Equality of the nonempty real traces of two closed extended-real intervals with finite
endpoints forces equality of their endpoint pairs. -/
lemma endpoints_eq_of_realTrace_eq
    {a1 b1 a2 b2 : EReal}
    (ha1_top : a1 ≠ (⊤ : EReal)) (ha1_bot : a1 ≠ (⊥ : EReal))
    (hb1_top : b1 ≠ (⊤ : EReal)) (hb1_bot : b1 ≠ (⊥ : EReal))
    (ha2_top : a2 ≠ (⊤ : EReal)) (ha2_bot : a2 ≠ (⊥ : EReal))
    (hb2_top : b2 ≠ (⊤ : EReal)) (hb2_bot : b2 ≠ (⊥ : EReal))
    (hNonempty :
      Set.Nonempty {x : ℝ | a1 ≤ ((x : ℝ) : EReal) ∧ (((x : ℝ) : EReal) ≤ b1)})
    (hEq :
      {x : ℝ | a1 ≤ ((x : ℝ) : EReal) ∧ (((x : ℝ) : EReal) ≤ b1)} =
        {x : ℝ | a2 ≤ ((x : ℝ) : EReal) ∧ (((x : ℝ) : EReal) ≤ b2)}) :
    a1 = a2 ∧ b1 = b2 := by
  obtain ⟨r, hr⟩ := hNonempty
  have hAB : a1.toReal ≤ b1.toReal := by
    have hr' : a1 ≤ (r : EReal) ∧ (r : EReal) ≤ b1 := hr
    rw [← coe_toReal ha1_top ha1_bot, ← coe_toReal hb1_top hb1_bot] at hr'
    exact (EReal.coe_le_coe_iff.mp hr'.1).trans (EReal.coe_le_coe_iff.mp hr'.2)
  change Real.toEReal ⁻¹' Set.Icc a1 b1 = Real.toEReal ⁻¹' Set.Icc a2 b2 at hEq
  rw [← coe_toReal ha1_top ha1_bot, ← coe_toReal hb1_top hb1_bot,
    ← coe_toReal ha2_top ha2_bot, ← coe_toReal hb2_top hb2_bot,
    preimage_coe_Icc, preimage_coe_Icc] at hEq
  obtain ⟨ha, hb⟩ := (Set.Icc_eq_Icc_iff hAB).mp hEq
  constructor
  · rw [← coe_toReal ha1_top ha1_bot, ← coe_toReal ha2_top ha2_bot, ha]
  · rw [← coe_toReal hb1_top hb1_bot, ← coe_toReal hb2_top hb2_bot, hb]

/-- Inclusion of real traces of closed extended-real intervals bounds the inner endpoints by
the outer endpoints when the inner trace is nonempty and the endpoints are finite. -/
lemma endpoint_le_of_realTrace_subset
    {a1 b1 a2 b2 : EReal}
    (ha1_top : a1 ≠ (⊤ : EReal)) (ha1_bot : a1 ≠ (⊥ : EReal))
    (hb1_top : b1 ≠ (⊤ : EReal)) (hb1_bot : b1 ≠ (⊥ : EReal))
    (_ha2_top : a2 ≠ (⊤ : EReal)) (_ha2_bot : a2 ≠ (⊥ : EReal))
    (_hb2_top : b2 ≠ (⊤ : EReal)) (_hb2_bot : b2 ≠ (⊥ : EReal))
    (hNonempty :
      Set.Nonempty {x : ℝ | a1 ≤ ((x : ℝ) : EReal) ∧ (((x : ℝ) : EReal) ≤ b1)})
    (hSubset :
      {x : ℝ | a1 ≤ ((x : ℝ) : EReal) ∧ (((x : ℝ) : EReal) ≤ b1)} ⊆
        {x : ℝ | a2 ≤ ((x : ℝ) : EReal) ∧ (((x : ℝ) : EReal) ≤ b2)}) :
    a2 ≤ a1 ∧ b1 ≤ b2 := by
  obtain ⟨r, hr⟩ := hNonempty
  have hr' : r ∈ Real.toEReal ⁻¹' Set.Icc a1 b1 := hr
  have hab : a1 ≤ b1 := hr'.1.trans hr'.2
  have ha : a1.toReal ∈ Real.toEReal ⁻¹' Set.Icc a1 b1 := by
    change (a1.toReal : EReal) ∈ Set.Icc a1 b1
    rw [coe_toReal ha1_top ha1_bot]
    exact ⟨le_rfl, hab⟩
  have hb : b1.toReal ∈ Real.toEReal ⁻¹' Set.Icc a1 b1 := by
    change (b1.toReal : EReal) ∈ Set.Icc a1 b1
    rw [coe_toReal hb1_top hb1_bot]
    exact ⟨hab, le_rfl⟩
  have ha' := (hSubset ha).1
  have hb' := (hSubset hb).2
  rw [coe_toReal ha1_top ha1_bot] at ha'
  rw [coe_toReal hb1_top hb1_bot] at hb'
  exact ⟨ha', hb'⟩

end EReal
