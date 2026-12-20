/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Bifunction.SliceDerivative
import Mathlib.Data.EReal.Inv
import Mathlib.Tactic.NormNum

/-!
# Directional secants of bifunctions

The directional difference quotient of an extended-real bifunction moves both arguments
by a common positive step. It is finite when both the base value and the value at the
moved pair are finite. If the base value is finite and the four reflected corners
alternate between positive and negative infinity, the quotient through the forward
corner is infinite with the sign of that corner.
-/

public section

namespace Bifunction

/-- For a finite base and an alternating reflected checkerboard at a common positive step,
the mixed directional secant through the forward corner is `⊤` or `⊥`. -/
theorem directionalDifferenceQuotient_infinite_of_checkerboard
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    {x : Fin m → ℝ} {y : Fin n → ℝ}
    {r : ℝ}
    (hFinite : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    (hr : 0 < r)
    (hChecker :
      let xPlus : Fin m → ℝ := u + r • (x - u)
      let xMinus : Fin m → ℝ := u - r • (x - u)
      let yPlus : Fin n → ℝ := v + r • (y - v)
      let yMinus : Fin n → ℝ := v - r • (y - v)
      (K xPlus yPlus = (⊤ : EReal) ∧
            K xMinus yPlus = (⊥ : EReal) ∧
            K xMinus yMinus = (⊤ : EReal) ∧
            K xPlus yMinus = (⊥ : EReal)) ∨
          (K xPlus yPlus = (⊥ : EReal) ∧
            K xMinus yPlus = (⊤ : EReal) ∧
            K xMinus yMinus = (⊥ : EReal) ∧
            K xPlus yMinus = (⊤ : EReal))) :
    directionalDifferenceQuotient K u v (x - u) (y - v) r = (⊤ : EReal) ∨
      directionalDifferenceQuotient K u v (x - u) (y - v) r = (⊥ : EReal) := by
  let xPlus : Fin m → ℝ := u + r • (x - u)
  let yPlus : Fin n → ℝ := v + r • (y - v)
  rcases hChecker with hTop | hBot
  · -- In the top-corner branch the mixed secant numerator is immediately `⊤`.
    left
    have hInvPos : (0 : EReal) < (((r⁻¹ : ℝ)) : EReal) := by
      exact_mod_cast inv_pos.mpr hr
    calc
      directionalDifferenceQuotient K u v (x - u) (y - v) r =
          ((K xPlus yPlus - K u v) / (r : EReal)) := by
            simp [directionalDifferenceQuotient, xPlus, yPlus]
      _ = (⊤ : EReal) := by
        rw [hTop.1, EReal.top_sub hFinite.1, div_eq_mul_inv]
        simpa [EReal.coe_inv] using (EReal.top_mul_of_pos hInvPos)
  · -- In the bottom-corner branch the same quotient is `⊥`.
    right
    have hInvPos : (0 : EReal) < (((r⁻¹ : ℝ)) : EReal) := by
      exact_mod_cast inv_pos.mpr hr
    calc
      directionalDifferenceQuotient K u v (x - u) (y - v) r =
          ((K xPlus yPlus - K u v) / (r : EReal)) := by
            simp [directionalDifferenceQuotient, xPlus, yPlus]
      _ = (⊥ : EReal) := by
        have hNumBot : K xPlus yPlus - K u v = (⊥ : EReal) := by
          simp [xPlus, yPlus, hBot.1, hFinite.2]
        rw [hNumBot, div_eq_mul_inv, mul_comm]
        simpa [EReal.coe_inv] using (EReal.mul_bot_of_pos hInvPos)

/-- Once both the base value and the moved mixed corner are finite, the
corresponding mixed directional quotient at a positive step cannot be `⊤` or `⊥`. -/
theorem directionalDifferenceQuotient_finite
    {m n : ℕ}
    {K : (Fin m → ℝ) → (Fin n → ℝ) → EReal}
    {u : Fin m → ℝ} {v : Fin n → ℝ}
    {uDir : Fin m → ℝ} {vDir : Fin n → ℝ}
    {r : ℝ}
    (hr : 0 < r)
    (hBase : K u v ≠ (⊤ : EReal) ∧ K u v ≠ (⊥ : EReal))
    (hMoved :
      K (u + r • uDir) (v + r • vDir) ≠ (⊤ : EReal) ∧
        K (u + r • uDir) (v + r • vDir) ≠ (⊥ : EReal)) :
    directionalDifferenceQuotient K u v uDir vDir r ≠ (⊤ : EReal) ∧
      directionalDifferenceQuotient K u v uDir vDir r ≠ (⊥ : EReal) := by
  let moved : EReal := K (u + r • uDir) (v + r • vDir)
  let base : EReal := K u v
  have hMoved' : moved ≠ (⊤ : EReal) ∧ moved ≠ (⊥ : EReal) := by
    simpa [moved] using hMoved
  have hBase' : base ≠ (⊤ : EReal) ∧ base ≠ (⊥ : EReal) := by
    simpa [base] using hBase
  rcases hMoved' with ⟨hMovedTop, hMovedBot⟩
  rcases hBase' with ⟨hBaseTop, hBaseBot⟩
  have hMovedReal : ((moved.toReal : ℝ) : EReal) = moved := by
    simpa using (EReal.coe_toReal hMovedTop hMovedBot)
  have hBaseReal : ((base.toReal : ℝ) : EReal) = base := by
    simpa using (EReal.coe_toReal hBaseTop hBaseBot)
  constructor
  · intro hTop
    have : ((((moved.toReal - base.toReal) / r : ℝ) : EReal)) = (⊤ : EReal) := by
      have hEq :
          directionalDifferenceQuotient K u v uDir vDir r =
            ((((moved.toReal - base.toReal) / r : ℝ) : EReal)) := by
        change (moved - base) / (r : EReal) =
          ((((moved.toReal - base.toReal) / r : ℝ) : EReal))
        rw [← hMovedReal, ← hBaseReal]
        norm_num [EReal.coe_sub, hr.ne', EReal.coe_div]
      simpa [hEq] using hTop
    simp at this
  · intro hBot
    have : ((((moved.toReal - base.toReal) / r : ℝ) : EReal)) = (⊥ : EReal) := by
      have hEq :
          directionalDifferenceQuotient K u v uDir vDir r =
            ((((moved.toReal - base.toReal) / r : ℝ) : EReal)) := by
        change (moved - base) / (r : EReal) =
          ((((moved.toReal - base.toReal) / r : ℝ) : EReal))
        rw [← hMovedReal, ← hBaseReal]
        norm_num [EReal.coe_sub, hr.ne', EReal.coe_div]
      simpa [hEq] using hBot
    simp at this

end Bifunction
