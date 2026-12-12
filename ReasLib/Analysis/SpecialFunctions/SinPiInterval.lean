/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The image and zero set of the scaled sine

The function `ReasLib.sinPiFunction` sends `x` to `sin (π * x)`. It maps
the interval `[0, 1/2]` onto `[0, 1]`, with a preimage of `y` given by
`arcsin y / π`. Its zero set consists exactly of the integers viewed as
real numbers.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Section 0.3.
-/

@[expose] public section

namespace ReasLib

/-- For `f(x) = sin (π x)`, one has
`f([0, 1/2]) = [0, 1]` and `f ⁻¹({0}) = ℤ`, etc. -/
noncomputable def sinPiFunction : ℝ → ℝ := fun x => Real.sin (Real.pi * x)

/-- Values of `sin (π x)` on `[0, 1/2]` lie in `[0, 1]`. -/
lemma sinPiFunction_image_subset_Icc :
    Set.image sinPiFunction (Set.Icc (0 : ℝ) (1 / 2)) ⊆ Set.Icc (0 : ℝ) 1 := by
  intro y hy
  rcases hy with ⟨x, hx, rfl⟩
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ (1 / 2 : ℝ) := hx.2
  have hpi0 : 0 ≤ Real.pi := le_of_lt Real.pi_pos
  have hpx0 : 0 ≤ Real.pi * x := mul_nonneg hpi0 hx0
  have hx1' : x ≤ (1 : ℝ) := by linarith
  have hpx1 : Real.pi * x ≤ Real.pi := by
    simpa using (mul_le_mul_of_nonneg_left hx1' hpi0)
  have hsin0 : 0 ≤ Real.sin (Real.pi * x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hpx0 hpx1
  have hsin1 : Real.sin (Real.pi * x) ≤ 1 := Real.sin_le_one _
  exact ⟨by simpa [sinPiFunction] using hsin0, by simpa [sinPiFunction] using hsin1⟩

/-- Every `y ∈ [0,1]` is of the form `sin (π x)` for some `x ∈ [0,1/2]`. -/
lemma sinPiFunction_surj_Icc :
    Set.Icc (0 : ℝ) 1 ⊆ Set.image sinPiFunction (Set.Icc (0 : ℝ) (1 / 2)) := by
  intro y hy
  rcases hy with ⟨hy0, hy1⟩
  refine ⟨Real.arcsin y / Real.pi, ?_, ?_⟩
  · have h0 : 0 ≤ Real.arcsin y / Real.pi := by
      exact div_nonneg ((Real.arcsin_nonneg).2 hy0) (le_of_lt Real.pi_pos)
    have h1' : Real.arcsin y / Real.pi ≤ (Real.pi / 2) / Real.pi := by
      exact
        div_le_div_of_nonneg_right (Real.arcsin_mem_Icc y).2 (le_of_lt Real.pi_pos)
    have h1'' : (Real.pi / 2) / Real.pi = (1 / 2 : ℝ) := by
      field_simp [Real.pi_ne_zero]
    have h1 : Real.arcsin y / Real.pi ≤ (1 / 2 : ℝ) := by
      simpa [h1''] using h1'
    exact ⟨h0, h1⟩
  · have hpi_ne : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    have hpi_mul : Real.pi * (Real.arcsin y / Real.pi) = Real.arcsin y := by
      field_simp [hpi_ne]
    have hy_neg : (-1 : ℝ) ≤ y := by linarith
    calc
      sinPiFunction (Real.arcsin y / Real.pi) =
          Real.sin (Real.pi * (Real.arcsin y / Real.pi)) := rfl
      _ = Real.sin (Real.arcsin y) := by simp [hpi_mul]
      _ = y := Real.sin_arcsin hy_neg hy1

/-- The image of `[0, 1/2]` under `x ↦ sin (π x)` is `[0, 1]`. -/
theorem sinPiFunction_image_half_interval :
    Set.image sinPiFunction (Set.Icc (0 : ℝ) (1 / 2)) = Set.Icc (0 : ℝ) 1 := by
  apply Set.ext
  intro y
  constructor
  · intro hy
    exact sinPiFunction_image_subset_Icc hy
  · intro hy
    exact sinPiFunction_surj_Icc hy

/-- The value `sin (π x)` is zero exactly when `x` is an integer. -/
lemma sinPiFunction_preimage_zero_iff (x : ℝ) :
    sinPiFunction x = 0 ↔ ∃ n : ℤ, (n : ℝ) = x := by
  constructor
  · intro hx
    have hx' : Real.sin (Real.pi * x) = 0 := by simpa [sinPiFunction] using hx
    rcases (Real.sin_eq_zero_iff).1 hx' with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    have := congrArg (fun t => t / Real.pi) hn
    simpa [mul_comm, mul_left_comm, mul_assoc, hpi] using this
  · rintro ⟨n, rfl⟩
    have hsin : Real.sin (Real.pi * (n : ℝ)) = 0 := by
      simpa [mul_comm] using (Real.sin_int_mul_pi n)
    simpa [sinPiFunction] using hsin

/-- The preimage of `{0}` under `x ↦ sin (π x)` is the set of integers. -/
theorem sinPiFunction_preimage_zero :
    sinPiFunction ⁻¹' ({0} : Set ℝ) = Set.range fun n : ℤ => (n : ℝ) := by
  apply Set.ext
  intro x
  constructor
  · intro hx
    have hx' : sinPiFunction x = 0 := by
      simpa using hx
    rcases (sinPiFunction_preimage_zero_iff (x := x)).1 hx' with ⟨n, hn⟩
    exact ⟨n, hn⟩
  · rintro ⟨n, rfl⟩
    have hx : sinPiFunction (n : ℝ) = 0 :=
      (sinPiFunction_preimage_zero_iff (x := (n : ℝ))).2 ⟨n, rfl⟩
    simpa using hx


end ReasLib

end
