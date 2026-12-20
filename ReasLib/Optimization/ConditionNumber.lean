/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.NNReal.Basic
public import ReasLib.Data.Real.Positive

/-!
# Condition number from smoothness and strong convexity

The condition number is the ratio of a nonnegative smoothness constant to a
strictly positive strong-convexity modulus. This module introduces the notation
`κ(Lf, σ)`, gives its quotient formula, and proves nonnegativity.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 10.
-/

@[expose] public section

noncomputable section

/-- The condition number formed from a nonnegative smoothness constant and a
strictly positive strong-convexity modulus. -/
def condition_number (Lf : NNReal) (σ : PosReal) : ℝ :=
  (Lf : ℝ) / (σ : ℝ)

notation "κ(" Lf ", " σ ")" => condition_number Lf σ

/-- Expanding the condition number gives the quotient of its scalar inputs. -/
@[simp] theorem condition_number_eq (Lf : NNReal) (σ : PosReal) :
    κ(Lf, σ) = (Lf : ℝ) / (σ : ℝ) :=
  rfl

/-- The condition number is nonnegative because its numerator is nonnegative
and its denominator is positive. -/
theorem condition_number_nonneg (Lf : NNReal) (σ : PosReal) :
    0 ≤ κ(Lf, σ) := by
  exact div_nonneg Lf.2 (le_of_lt σ.2)

end
