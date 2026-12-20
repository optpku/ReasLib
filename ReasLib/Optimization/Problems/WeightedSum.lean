/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.Linarith

/-!
# Tradeoffs for weighted-sum minimizers

For two real-valued functions on a common feasible set, increasing the
nonnegative weight on the second term in a weighted sum weakly decreases
its value at a minimizer and weakly increases the first term's value.
The proof compares each minimizer with the other at its own weight.
-/

public section

namespace ReasLib.Optimization

/-- If `a₁` and `a₂` minimize `f + t₁ * g` and `f + t₂ * g`, respectively, and both
belong to the same feasible set `s`, then increasing the weight from `0 ≤ t₁` to
`t₂ > t₁` weakly increases the value of `f` and weakly decreases the value of `g`. -/
theorem weightedSum_minimizer_tradeoff {α : Type*} (f g : α → ℝ) (s : Set α)
    {a₁ a₂ : α} {t₁ t₂ : ℝ} (ha₁ : a₁ ∈ s) (ha₂ : a₂ ∈ s)
    (hmin₁ : IsMinOn (fun a ↦ f a + t₁ * g a) s a₁)
    (hmin₂ : IsMinOn (fun a ↦ f a + t₂ * g a) s a₂)
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ < t₂) :
    f a₁ ≤ f a₂ ∧ g a₂ ≤ g a₁ := by
  have hcompare₁ : f a₁ + t₁ * g a₁ ≤ f a₂ + t₁ * g a₂ :=
    (isMinOn_iff.mp hmin₁) a₂ ha₂
  have hcompare₂ : f a₂ + t₂ * g a₂ ≤ f a₁ + t₂ * g a₁ :=
    (isMinOn_iff.mp hmin₂) a₁ ha₁
  have hproduct : (t₂ - t₁) * (g a₂ - g a₁) ≤ 0 := by
    nlinarith only [hcompare₁, hcompare₂]
  have hg : g a₂ ≤ g a₁ :=
    sub_nonpos.mp (nonpos_of_mul_nonpos_right hproduct (sub_pos.mpr ht₁₂))
  have hscaled := mul_le_mul_of_nonneg_left hg ht₁
  exact ⟨by linarith only [hcompare₁, hscaled], hg⟩

end ReasLib.Optimization
