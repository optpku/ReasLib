/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
Integration reference: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
Project repository: https://github.com/optpku/ReasLib
-/
module

public import ReasLib.NumberTheory.LSeries.ZetaZeros

/-!
# Local API for Mathlib's completed Riemann zeta and xi functions

This file records basic local facts about Mathlib's `completedRiemannZeta`

`Λ(s) = Γ_ℝ(s) * ζ(s)`.

It also defines the classical entire Riemann xi function
`ξ(s) = s * (s - 1) * Λ(s) / 2` via the pole-removed expression
`(s * (s - 1) * Λ₀(s) + 1) / 2`.  This is the object whose genus-one Hadamard product is used in
Kadiri-style zero-free region arguments.  This file only supplies the elementary bridge facts; the
Hadamard product is specialized in `ReasLib.NumberTheory.LSeries.ZetaHadamard`, while the
xi logarithmic-derivative zero-sum bridge is also recorded there under explicit convergence,
nonvanishing, and point-not-a-zero hypotheses.

## References

* [kadiri2005] for the explicit zero-free-region context motivating the xi/log-derivative bridge
-/

@[expose] public section

noncomputable section

open Complex

namespace Complex

/-! ## The entire Riemann xi function -/

/-- The classical entire Riemann xi function, defined using the pole-removed completed zeta
function `Λ₀`.

Away from `0` and `1`, this agrees with `s * (s - 1) * completedRiemannZeta s / 2`; see
`riemannXi_eq_mul_completedRiemannZeta`. -/
noncomputable def riemannXi (s : ℂ) : ℂ :=
  (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2

/-- The normalization value `ξ(0) = 1 / 2`, immediate from the pole-removed definition. -/
theorem riemannXi_zero : riemannXi 0 = 1 / 2 := by
  simp [riemannXi]

/-- The Riemann xi function is not identically zero. -/
theorem riemannXi_nontrivial : ∃ s : ℂ, riemannXi s ≠ 0 := by
  refine ⟨0, ?_⟩
  simp [riemannXi_zero]

/-- The Riemann xi function is entire. -/
theorem differentiable_riemannXi : Differentiable ℂ riemannXi := by
  exact (((differentiable_id.mul (differentiable_id.sub (differentiable_const (1 : ℂ)))).mul
    differentiable_completedZeta₀).add (differentiable_const (1 : ℂ))).div_const 2

/-- Away from the poles of `completedRiemannZeta`, `riemannXi` is the classical product
`s * (s - 1) * completedRiemannZeta s / 2`. -/
theorem riemannXi_eq_mul_completedRiemannZeta {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    riemannXi s = s * (s - 1) * completedRiemannZeta s / 2 := by
  rw [riemannXi, completedRiemannZeta_eq]
  have h1ms : 1 - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
  field_simp [hs0, h1ms]
  ring

/-- Functional equation for the Riemann xi function. -/
theorem riemannXi_one_sub (s : ℂ) : riemannXi (1 - s) = riemannXi s := by
  rw [riemannXi, riemannXi, completedRiemannZeta₀_one_sub]
  ring

theorem riemannXi_ne_zero_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    riemannXi s ≠ 0 := by
  by_cases h1 : s = 1
  · subst s
    norm_num [riemannXi]
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
  rw [riemannXi_eq_mul_completedRiemannZeta h0 h1]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1))
    (riemannZeta.completed_ne_zero_of_one_le_re hs)) two_ne_zero

/-- The zeros of xi are exactly the zeta zeros in the open critical strip. -/
theorem riemannXi_eq_zero_iff {s : ℂ} :
    riemannXi s = 0 ↔ s.re ∈ Set.Ioo (0 : ℝ) 1 ∧ riemannZeta s = 0 := by
  have hstrip : riemannXi s = 0 → s.re ∈ Set.Ioo (0 : ℝ) 1 := by
    intro hz
    refine ⟨lt_of_not_ge fun h ↦ ?_, lt_of_not_ge fun h ↦ riemannXi_ne_zero_of_one_le_re h hz⟩
    rw [← riemannXi_one_sub] at hz
    exact riemannXi_ne_zero_of_one_le_re (by simpa using h) hz
  by_cases h : s.re ∈ Set.Ioo (0 : ℝ) 1
  · have h0 : s ≠ 0 := by rintro rfl; norm_num at h
    have h1 : s ≠ 1 := by rintro rfl; norm_num at h
    rw [riemannXi_eq_mul_completedRiemannZeta h0 h1,
      riemannZeta.completed_eq_mul_gamma (Gammaℝ_ne_zero_of_re_pos h.1)]
    simp [h, h0, sub_ne_zero.mpr h1, Gammaℝ_ne_zero_of_re_pos h.1]
  · exact iff_of_false (mt hstrip h) (fun ht ↦ h ht.1)

end Complex

/-- An equivalent statement of RH which needs no exceptions for poles or trivial zeros. -/
theorem riemannHypothesis_iff_riemannXi :
    RiemannHypothesis ↔ ∀ s : ℂ, Complex.riemannXi s = 0 → s.re = 1 / 2 := by
  constructor
  · intro h s hs
    obtain ⟨hstrip, hz⟩ := Complex.riemannXi_eq_zero_iff.mp hs
    refine h s hz ?_ (riemannZeta.ne_one_of_zero hz)
    rintro ⟨n, rfl⟩
    have := hstrip.1
    norm_num [Complex.mul_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · exact fun h s hz ht _ ↦ h s (Complex.riemannXi_eq_zero_iff.mpr
      ⟨riemannZeta.re_mem_Ioo_of_zero_of_not_trivial hz ht, hz⟩)
