/-
Copyright (c) 2026 Wanli Ma. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wanli Ma
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import ReasLib.Analysis.Complex.Phase
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Principal polar coordinates of complex numbers

The sine and cosine coordinates of a unit-circle point determine a
unique angle in `(-π, π]`. Equal positive-radius polar exponentials
have the same radius and angles differing by an integer multiple of
`2π`. Every nonzero complex number therefore has a unique polar
representation with positive radius and angle in `(-π, π]`, given
by its norm and principal argument.
-/

@[expose] public section

namespace Real

open Complex

/-- Unit-circle sine and cosine coordinates determine a unique angle in (-π, π]. -/
theorem existsUnique_angle_in_Ioc_neg_pi_pi_of_sq_add_sq_eq_one
    (x y : ℝ) (hxy : x ^ 2 + y ^ 2 = 1) :
    ∃! θ : ℝ,
      θ ∈ Set.Ioc (-Real.pi) Real.pi ∧
      Real.sin θ = x ∧ Real.cos θ = y := by
  let z : ℂ := y + x * I
  have hz : ‖z‖ = 1 := by
    have hs : ‖z‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, normSq_add_mul_I, add_comm, hxy]
    nlinarith [norm_nonneg z]
  have he : ∀ θ : ℝ, Real.sin θ = x ∧ Real.cos θ = y ↔ Complex.exp (θ * I) = z := by
    intro θ
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [z, Complex.ext_iff, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re,
      Complex.mul_I_im, Complex.add_im, Complex.ofReal_im, neg_zero, add_zero, zero_add, and_comm]
  refine ⟨arg z, ⟨arg_mem_Ioc z, (he _).mpr (exp_arg_mul_I_of_norm_eq_one hz)⟩, ?_⟩
  rintro θ ⟨hθ, heq⟩
  rw [← (he θ).mp heq]
  exact (Circle.arg_exp hθ.1 hθ.2).symm

end Real

namespace Complex

/-- Equal positive-radius polar exponentials have equal radii and angles differing by an integer multiple of 2π. -/
theorem polar_exp_eq
    (r s θ α : ℝ)
    (hr : 0 < r)
    (hs : 0 < s)
    (hEq : (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) =
      (s : ℂ) * Complex.exp (Complex.I * (α : ℂ))) :
    r = s ∧ ∃ k : ℤ, θ = α + 2 * Real.pi * (k : ℝ) := by
  rw [mul_comm I, mul_comm I (α : ℂ)] at hEq
  have hrs : r = s := by
    simpa only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hr, abs_of_pos hs,
      norm_exp_ofReal_mul_I, mul_one] using congrArg norm hEq
  subst s
  obtain ⟨k, hk⟩ := exp_mul_I_eq_exp_mul_I_iff.mp
    (mul_left_cancel₀ (ofReal_ne_zero.mpr hr.ne') hEq)
  exact ⟨rfl, k, by rw [hk, mul_comm (k : ℝ)]⟩

/-- Every nonzero complex number has unique positive-radius polar coordinates with angle in (-π, π]. -/
theorem existsUnique_polar_coordinates_Ioc
    (z : ℂ) (hz : z ≠ 0) :
    ∃! p : ℝ × ℝ,
      0 < p.1 ∧
      p.2 ∈ Set.Ioc (-Real.pi) Real.pi ∧
      z = (p.1 : ℂ) * Complex.exp (Complex.I * (p.2 : ℂ)) := by
  refine ⟨(‖z‖, arg z), ⟨norm_pos_iff.mpr hz, arg_mem_Ioc z, ?_⟩, ?_⟩
  · simp only [mul_comm I, ← phaseFactor_eq_exp_arg_mul_I, mul_comm (‖z‖ : ℂ), phaseFactor_mul_norm]
  · rintro ⟨r, θ⟩ ⟨hr, hθ, he⟩
    change z = (r : ℂ) * exp (I * θ) at he
    rw [he, mul_comm I]
    exact (norm_arg_eq_of_polar hr hθ).symm

end Complex
