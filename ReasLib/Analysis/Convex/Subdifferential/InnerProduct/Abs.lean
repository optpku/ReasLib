/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
Project repository: https://github.com/optpku/ReasLib
-/

/- Subdifferential API; see docs/subdifferential.md for representation and topology conventions. -/
module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Basic.Real.Sign
public import ReasLib.Analysis.Convex.Subdifferential.Within.Calculus
public import ReasLib.Analysis.Convex.Subdifferential.Within.InnerProduct
public import ReasLib.Analysis.Convex.EuclideanSubdifferentialGradient

/-!
# Subdifferential of the absolute value

In the inner-product and Euclidean representations, the subdifferential of the real
absolute value is the closed interval `[-1, 1]` at zero and the singleton containing
the sign of the argument everywhere else. The interval is characterized by the slopes
`v` satisfying `v * y ≤ |y|` for every real `y`.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 3.
-/

@[expose] public section

section

open Set InnerProductSpace
open scoped Gradient

/-- The inner-product subdifferential of the absolute value is the interval at zero and the
singleton containing the sign away from zero. -/
theorem innerProductSubdifferentialAt_abs (x : ℝ) :
    innerProductSubdifferentialAt abs x = if x=0 then Icc (-1) 1 else {Real.sign x} := by
  classical
  by_cases hx : x=0
  · subst x
    simp only [ite_true]
    ext z
    rw [mem_innerProductSubdifferentialAt_iff]
    change toDualMap ℝ ℝ z ∈ strongDualSubdifferential (fun y : ℝ => (‖y‖ : EReal)) 0 ↔ _
    rw [mem_strongDualSubdifferential_norm_zero_iff]
    simpa only [(toDualMap ℝ ℝ).norm_map,Real.norm_eq_abs,mem_Icc] using (abs_le (a:=z) (b:=1))
  · rw [ite_eq_right hx,← innerProductSubdifferentialWithinAt_univ]
    have hd : HasGradientAt abs (Real.sign x) x := by
      obtain hn | hp := lt_or_gt_of_ne hx
      · simpa [Real.sign_of_neg hn] using (hasDerivAt_abs_neg hn).hasGradientAt
      · simpa [Real.sign_of_pos hp] using (hasDerivAt_abs_pos hp).hasGradientAt
    ext z
    rw [mem_innerProductSubdifferentialWithinAt_iff,
      subdifferentialWithinAt_eq_singleton (by simp) (by simpa only [Real.norm_eq_abs] using! (convexOn_norm (s:=(univ:Set ℝ)) convex_univ)) hd.hasFDerivAt]
    exact (toDualMap ℝ ℝ).injective.eq_iff

/-- Every slope in `[-1, 1]` satisfies the supporting-line inequality for the absolute value. -/
lemma abs_subgradientIneq_zero_of_mem_Icc {v : ℝ} (hv : v ∈ Set.Icc (-1 : ℝ) 1) :
    ∀ y : ℝ, |y| ≥ v * y := by
  intro y
  have hv_abs : |v| ≤ 1 := by
    exact abs_le.2 ⟨hv.1, hv.2⟩
  have hmul_abs : |v * y| ≤ |y| := by
    calc
      |v * y| = |v| * |y| := by rw [abs_mul]
      _ ≤ 1 * |y| := by
        exact mul_le_mul_of_nonneg_right hv_abs (abs_nonneg y)
      _ = |y| := by ring
  simpa [ge_iff_le] using le_trans (le_abs_self (v * y)) hmul_abs

/-- Membership in the Euclidean subdifferential of the absolute value at zero is membership in
the interval `[-1, 1]`. -/
lemma mem_euclideanSubdifferentialAt_abs_zero_iff {z : ℝ} :
    z ∈ euclideanSubdifferentialAt (fun y : ℝ ↦ |y|) 0 ↔ z ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [mem_euclideanSubdifferentialAt_iff, subdifferentialAt, mem_strongDualSubdifferential,
    mem_subdifferential, is_subgradient_at_coe_iff]
  simp only [sub_zero, abs_zero, zero_add]
  have happly : ∀ y : ℝ, (toDualMap ℝ ℝ z : Module.Dual ℝ ℝ) y = z * y := by
    intro y
    simpa [InnerProductSpace.toDualMap_apply_apply] using (RCLike.inner_apply' z y)
  constructor
  · intro hz
    constructor
    · have hneg : |(-1 : ℝ)| ≥ z * (-1 : ℝ) := by simpa [happly (-1)] using hz (-1)
      norm_num at hneg
      linarith
    · have hpos : |(1 : ℝ)| ≥ z * (1 : ℝ) := by simpa [happly 1] using hz 1
      norm_num at hpos
      linarith
  · intro hz y
    simpa [happly y] using abs_subgradientIneq_zero_of_mem_Icc hz y

/-- The gradient of the absolute value on the real line is the sign function. -/
lemma gradient_abs_eq_sign (x : ℝ) :
    ∇ (fun y : ℝ ↦ |y|) x = Real.sign x := by
  rw [gradient_eq_deriv']
  by_cases hpos : 0 < x
  · rw [deriv_abs_pos hpos, Real.sign_of_pos hpos]
  · have hnonpos : x ≤ 0 := le_of_not_gt hpos
    by_cases hneg : x < 0
    · rw [deriv_abs_neg hneg, Real.sign_of_neg hneg]
    · have hx : x = 0 := le_antisymm hnonpos (le_of_not_gt hneg)
      subst hx
      rw [deriv_abs_zero]
      simp

/-- The Euclidean subdifferential of the absolute value is interval-valued at zero and a singleton
containing the sign elsewhere. -/
theorem euclidean_subdifferentialAt_abs_eq_piecewise
    (x : ℝ) :
    euclideanSubdifferentialAt (fun y : ℝ ↦ |y|) x =
      if x = 0 then Set.Icc (-1 : ℝ) 1 else {Real.sign x} := by
  by_cases hx : x = 0
  · subst x
    ext z
    rw [ite_eq_left rfl]
    exact mem_euclideanSubdifferentialAt_abs_zero_iff
  · have hconvex : ConvexOn ℝ Set.univ (fun y : ℝ ↦ |y|) := by
      simpa [Real.norm_eq_abs] using!
        (convexOn_univ_norm : ConvexOn ℝ Set.univ (fun y : ℝ ↦ ‖y‖))
    have hdiff : DifferentiableAt ℝ (fun y : ℝ ↦ |y|) x := differentiableAt_abs hx
    rw [ite_eq_right hx]
    simpa only [gradient_abs_eq_sign] using
      (euclideanSubdifferentialAt_eq_singleton_gradient_of_differentiableAt hconvex hdiff)

/-- At zero, the Euclidean subdifferential of the absolute value is `[-1, 1]`. -/
@[simp] theorem euclidean_subdifferentialAt_abs_zero :
    euclideanSubdifferentialAt (fun y : ℝ ↦ |y|) 0 = Set.Icc (-1 : ℝ) 1 := by
  simpa using euclidean_subdifferentialAt_abs_eq_piecewise 0

/-- Away from zero, the Euclidean subdifferential of the absolute value is the singleton sign. -/
theorem euclidean_subdifferentialAt_abs_eq_singleton_sign_of_ne_zero
    {x : ℝ} (hx : x ≠ 0) :
    euclideanSubdifferentialAt (fun y : ℝ ↦ |y|) x = {Real.sign x} := by
  simpa [hx] using euclidean_subdifferentialAt_abs_eq_piecewise x

/-- Membership in the Euclidean subdifferential of the absolute value is characterized by its sign
away from zero and the bound `|z| ≤ 1` at zero. -/
theorem mem_euclideanSubdifferentialAt_abs_iff_sign_or_bound
    {x z : ℝ} :
    z ∈ euclideanSubdifferentialAt (fun y : ℝ ↦ |y|) x ↔
      (x ≠ 0 → z = Real.sign x) ∧ (x = 0 → |z| ≤ 1) := by
  by_cases hx : x = 0
  · subst hx
    rw [euclidean_subdifferentialAt_abs_zero, Set.mem_Icc]
    constructor
    · rintro ⟨hz_left, hz_right⟩
      exact ⟨fun h => (h rfl).elim, fun _ => abs_le.2 ⟨hz_left, hz_right⟩⟩
    · rintro ⟨_, hz⟩
      exact abs_le.1 (hz rfl)
  · rw [euclidean_subdifferentialAt_abs_eq_singleton_sign_of_ne_zero hx, Set.mem_singleton_iff]
    constructor
    · intro hz
      exact ⟨fun _ => by simpa using hz, fun hzero => (hx hzero).elim⟩
    · rintro ⟨hz, _⟩
      exact hz hx
