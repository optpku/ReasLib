/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Terence Tao
ReasBook module-path adaptation: Chengliang Tan.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import ReasLib.Algebra.BigOperators.ProductDefect
import Mathlib.Tactic.Linarith

/-!
# Inversion and conjugation in the closed unit disk

One minus the squared norm bounds the weighted difference between the inverse
and conjugate of a disk point. The corresponding product bound holds for
multisets of disk points.
-/

public section

namespace Complex

/-- The product of the norms of a multiset of complex numbers is nonnegative. -/
lemma prod_norm_nonneg (s : Multiset ℂ) : 0 ≤ (s.map (fun z => ‖z‖)).prod :=
  Multiset.prod_map_nonneg (fun z _ => norm_nonneg z)

/-- The product of the norms of points in the closed unit disk is at most one. -/
lemma prod_norm_le_one : ∀ (s : Multiset ℂ), (∀ z ∈ s, ‖z‖ ≤ 1) →
    (s.map (fun z => ‖z‖)).prod ≤ 1 := by
  intro s hs
  simpa only [Multiset.prod_map_one] using
    Multiset.prod_map_le_prod_map₀ (fun z : ℂ => ‖z‖) (fun _ => 1) (fun z _ => norm_nonneg z) hs

/-- For `w` in the closed unit disk, `‖w‖ · ‖w⁻¹ - conj w‖ ≤ 1 - ‖w‖²`,
with equality at every nonzero point. At zero the factor `‖w‖` makes the
left-hand side vanish. -/
lemma norm_mul_norm_inv_sub_conj_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖w‖ * ‖w⁻¹ - (starRingEnd ℂ) w‖ ≤ 1 - ‖w‖ ^ 2 := by
  rcases eq_or_ne w 0 with rfl | hne
  · simp
  · have hkey : w * (w⁻¹ - (starRingEnd ℂ) w) = 1 - ((‖w‖ : ℝ) : ℂ) ^ 2 := by
      rw [mul_sub, mul_inv_cancel₀ hne, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    have h1 : ‖w‖ * ‖w⁻¹ - (starRingEnd ℂ) w‖ = ‖(1 : ℂ) - ((‖w‖ : ℝ) : ℂ) ^ 2‖ := by
      rw [← Complex.norm_mul, hkey]
    rw [h1]
    have h2 : ((1 : ℂ) - ((‖w‖ : ℝ) : ℂ) ^ 2) = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
    rw [h2, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by nlinarith [norm_nonneg w])]

/-- For a multiset of points in the closed unit disk, the product of their
norms times the sum of their inverse-minus-conjugate norms is at most one
minus the square of the product. -/
theorem prod_norm_mul_sum_norm_inv_sub_conj_le :
    ∀ (s : Multiset ℂ), (∀ z ∈ s, ‖z‖ ≤ 1) →
      (s.map (fun z => ‖z‖)).prod * (s.map (fun z => ‖z⁻¹ - (starRingEnd ℂ) z‖)).sum
        ≤ 1 - ((s.map (fun z => ‖z‖)).prod) ^ 2 := by
  intro s hs
  exact Multiset.prod_mul_sum_map_le_one_sub_prod_sq s (fun z => ‖z‖)
    (fun z => ‖z⁻¹ - (starRingEnd ℂ) z‖) (fun z _ => norm_nonneg z) hs
    (fun z hz => norm_mul_norm_inv_sub_conj_le (hs z hz))

end Complex
