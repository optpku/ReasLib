/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.EReal.Operations

/-!
# Bounds for weighted sums of extended real numbers

A weighted sum with nonnegative real coefficients stays strictly above
`⊥` when both summands are strictly above `⊥`. It stays strictly below
`⊤` when both summands are strictly below `⊤`. The coefficients may be zero.
-/

public section

namespace EReal

/-- A nonnegative weighted sum of two `EReal` values strictly above `⊥`
is still strictly above `⊥`. -/
lemma bot_lt_weightedSum
    {x y : EReal} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : (⊥ : EReal) < x) (hy : (⊥ : EReal) < y) :
    (⊥ : EReal) < (a : EReal) * x + (b : EReal) * y := by
  -- Each nonnegative weighted term avoids `⊥`, so their sum avoids `⊥` as well.
  have hx_ne_bot : x ≠ (⊥ : EReal) := (bot_lt_iff_ne_bot.mp hx)
  have hy_ne_bot : y ≠ (⊥ : EReal) := (bot_lt_iff_ne_bot.mp hy)
  have ha_ereal_nonneg : (0 : EReal) ≤ (a : EReal) := by
    exact_mod_cast ha
  have hb_ereal_nonneg : (0 : EReal) ≤ (b : EReal) := by
    exact_mod_cast hb
  have hax_ne_bot : (a : EReal) * x ≠ (⊥ : EReal) := by
    rw [EReal.mul_ne_bot]
    refine ⟨Or.inl (EReal.coe_ne_bot a), Or.inr hx_ne_bot, Or.inl (EReal.coe_ne_top a),
      Or.inl ha_ereal_nonneg⟩
  have hby_ne_bot : (b : EReal) * y ≠ (⊥ : EReal) := by
    rw [EReal.mul_ne_bot]
    refine ⟨Or.inl (EReal.coe_ne_bot b), Or.inr hy_ne_bot, Or.inl (EReal.coe_ne_top b),
      Or.inl hb_ereal_nonneg⟩
  exact bot_lt_iff_ne_bot.mpr ((EReal.add_ne_bot_iff).2 ⟨hax_ne_bot, hby_ne_bot⟩)

/-- A nonnegative weighted sum of two `EReal` values strictly below `⊤`
is still strictly below `⊤`. -/
lemma weightedSum_lt_top
    {x y : EReal} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x < (⊤ : EReal)) (hy : y < (⊤ : EReal)) :
    (a : EReal) * x + (b : EReal) * y < (⊤ : EReal) := by
  -- Each nonnegative weighted term avoids `⊤`, and then `EReal.add_lt_top` finishes.
  have hx_ne_top : x ≠ (⊤ : EReal) := (lt_top_iff_ne_top.mp hx)
  have hy_ne_top : y ≠ (⊤ : EReal) := (lt_top_iff_ne_top.mp hy)
  have hax_ne_top : (a : EReal) * x ≠ (⊤ : EReal) := by
    rw [EReal.mul_ne_top]
    refine ⟨Or.inl (EReal.coe_ne_bot a), Or.inl ?_, Or.inl (EReal.coe_ne_top a), Or.inr hx_ne_top⟩
    exact_mod_cast ha
  have hby_ne_top : (b : EReal) * y ≠ (⊤ : EReal) := by
    rw [EReal.mul_ne_top]
    refine ⟨Or.inl (EReal.coe_ne_bot b), Or.inl ?_, Or.inl (EReal.coe_ne_top b), Or.inr hy_ne_top⟩
    exact_mod_cast hb
  exact EReal.add_lt_top hax_ne_top hby_ne_top

end EReal
