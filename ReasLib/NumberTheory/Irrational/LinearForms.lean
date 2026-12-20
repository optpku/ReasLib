/-
Project repository: https://github.com/optpku/ReasLib
-/

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Irrationality from small integer linear forms

For rational x with denominator d, the ℤ-span of 1 and x is contained
in the discrete subgroup (1/d)ℤ.
-/

open Filter

/-- Nonzero elements of the integer span of 1 and x approaching zero
force x to be irrational. The coefficients can vary freely along the filter. -/
theorem irrational_of_tendsto_zero_of_mem_span_pair {ι : Type*} {l : Filter ι} [l.NeBot]
    {x : ℝ} {u : ι → ℝ} (h : Tendsto u l (nhds 0))
    (hu : ∀ᶠ i in l, u i ≠ 0) (hs : ∀ᶠ i in l, u i ∈ Submodule.span ℤ {1, x}) :
    Irrational x := by
  rintro ⟨q, rfl⟩
  have ht : Tendsto (fun i ↦ |u i * q.den|) l (nhds 0) := by
    simpa only [zero_mul, abs_zero] using (h.mul_const (q.den : ℝ)).abs
  obtain ⟨i, hi, hmem, hsmall⟩ := (hu.and (hs.and (ht.eventually (gt_mem_nhds zero_lt_one)))).exists
  obtain ⟨a, b, he⟩ := Submodule.mem_span_pair.mp hmem
  let z : ℤ := a * q.den + b * q.num
  have hz : u i * q.den = (z : ℝ) := by
    rw [← he, zsmul_eq_mul, zsmul_eq_mul, mul_one, add_mul, mul_assoc]
    have heq : (q : ℝ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
    rw [heq]
    simp only [z, Int.cast_add, Int.cast_mul, Int.cast_natCast]
  change |u i * q.den| < 1 at hsmall
  rw [hz] at hsmall
  have : |z| < 1 := by exact_mod_cast hsmall
  rw [abs_lt] at this
  rw [show z = 0 by omega, Int.cast_zero] at hz
  exact mul_ne_zero hi (Nat.cast_ne_zero.mpr q.den_nz) hz
