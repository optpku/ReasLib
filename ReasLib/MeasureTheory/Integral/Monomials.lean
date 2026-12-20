/-
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, Terence Tao, sendov
ReasBook module-path adaptation: Chengliang Tan.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Interval integrals of monomials

A finite sum of real monomials can be integrated term by term between arbitrary real endpoints.
-/

public section

open MeasureTheory

namespace intervalIntegral

/-- The interval integral of a finite sum of real monomials with coefficients `a j` and natural
exponents `m j` is the sum of their power antiderivative differences at `u` and `v`. -/
theorem integral_finsetSum_const_mul_pow {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) (m : ι → ℕ) (u v : ℝ) :
    (∫ t in u..v, ∑ j ∈ s, a j * t ^ m j)
      = ∑ j ∈ s, a j * ((v ^ (m j + 1) - u ^ (m j + 1)) / ((m j : ℝ) + 1)) := by
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, integral_pow]
  · exact fun j _ => (intervalIntegrable_pow (m j)).const_mul (a j)

end intervalIntegral
