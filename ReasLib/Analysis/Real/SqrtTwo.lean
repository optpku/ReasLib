/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Order.CompleteField
public import Mathlib.Analysis.Real.Sqrt

/-!
# The positive square root of two

There is exactly one positive real number whose square is two.
`sqrtTwo` is this number, defined as `Real.sqrt 2`. The specification
and uniqueness lemmas identify any positive solution of the equation
with `sqrtTwo`.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Chapter 1, Section 1.2.
-/

@[expose] public section SqrtTwo

/-- There exists a unique positive real number whose square is two. -/
public theorem exists_unique_pos_sq_eq_two : ∃! r : ℝ, 0 < r ∧ r ^ 2 = (2 : ℝ) := by
  refine ⟨Real.sqrt 2, ?_, ?_⟩
  · constructor
    · exact Real.sqrt_pos.2 (by norm_num)
    · simp
  · intro r hr
    rcases hr with ⟨hrpos, hrpow⟩
    have h := congrArg Real.sqrt hrpow
    have h_abs : |r| = Real.sqrt 2 := by
      simpa [Real.sqrt_sq_eq_abs] using h
    have hr_abs : r = |r| := (abs_of_pos hrpos).symm
    calc
      r = |r| := hr_abs
      _ = Real.sqrt 2 := h_abs

/-- The positive real square root of two. -/
public noncomputable def sqrtTwo : ℝ := Real.sqrt 2

/-- The positive element `sqrtTwo` satisfies `sqrtTwo ^ 2 = 2`. -/
public lemma sqrtTwo_spec : 0 < sqrtTwo ∧ sqrtTwo ^ 2 = (2 : ℝ) := by
  constructor
  · exact Real.sqrt_pos.2 (by norm_num)
  · simp [sqrtTwo]

/-- Uniqueness of the positive real square root of two. -/
public lemma sqrtTwo_unique {r : ℝ} (hr : 0 < r ∧ r ^ 2 = (2 : ℝ)) : r = sqrtTwo := by
  obtain ⟨r₀, hr₀, huniq⟩ := exists_unique_pos_sq_eq_two
  have hr_eq : r = r₀ := huniq _ hr
  have hsqrt_eq : sqrtTwo = r₀ := huniq _ sqrtTwo_spec
  exact hr_eq.trans hsqrt_eq.symm

end SqrtTwo
