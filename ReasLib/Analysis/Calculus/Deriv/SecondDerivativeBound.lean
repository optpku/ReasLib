/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Second derivative bounds on real intervals

For a function that is twice continuously differentiable within a closed
interval and differentiable at its endpoints, an upper bound on the
second derivative in the interior bounds the increase of the first
derivative by that bound times the interval length. On an interval
starting at zero, if the initial derivative is negative and the second
derivative is bounded above by a positive `M`, every interior minimizer
lies at least `-deriv φ 0 / M` from zero.
-/

public section

open Set

/-- If a real function is twice continuously differentiable on `[a, b]` with `a < b`
and differentiable at both endpoints, an upper bound `M` for its second derivative
on `(a, b)` bounds the increase of its first derivative by `M * (b - a)`. -/
theorem ContDiffOn.deriv_sub_le_mul_sub_of_iteratedDeriv_two_le
    {f : ℝ → ℝ} {a b M : ℝ}
    (hab : a < b) (hC2 : ContDiffOn ℝ 2 f (Icc a b))
    (ha : DifferentiableAt ℝ f a) (hb : DifferentiableAt ℝ f b)
    (hbound : ∀ x ∈ Ioo a b, iteratedDeriv 2 f x ≤ M) :
    deriv f b - deriv f a ≤ M * (b - a) := by
  have hs : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hg_cont : ContinuousOn (derivWithin f (Icc a b)) (Icc a b) := by
    simpa only [iteratedDerivWithin_one] using
      hC2.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) hs
  have hg_diff : DifferentiableOn ℝ (derivWithin f (Icc a b)) (Icc a b) := by
    simpa only [iteratedDerivWithin_one] using
      hC2.differentiableOn_iteratedDerivWithin (m := 1) (by norm_num) hs
  have hg_bound : ∀ x ∈ interior (Icc a b), deriv (derivWithin f (Icc a b)) x ≤ M := by
    rw [interior_Icc]
    intro x hx
    have hnhds := Icc_mem_nhds hx.1 hx.2
    calc
      deriv (derivWithin f (Icc a b)) x =
          derivWithin (derivWithin f (Icc a b)) (Icc a b) x :=
        (derivWithin_of_mem_nhds hnhds).symm
      _ = iteratedDerivWithin 2 f (Icc a b) x := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one]
      _ = iteratedDeriv 2 f x :=
        iteratedDerivWithin_eq_iteratedDeriv hs (hC2.contDiffAt hnhds) ⟨hx.1.le, hx.2.le⟩
      _ ≤ M := hbound x hx
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb_mem : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  simpa only [ha.derivWithin (hs a ha_mem), hb.derivWithin (hs b hb_mem)] using
    (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hg_cont (hg_diff.mono interior_subset)
      hg_bound a ha_mem b hb_mem hab.le

/-- If a real function `φ` is twice continuously differentiable on `[0, b]`,
has negative derivative at zero, and has second derivative at most a positive `M`
throughout `[0, b]`, then any minimizer `αStar` on `[0, b]` that lies in `(0, b)`
satisfies `-deriv φ 0 / M ≤ αStar`. -/
theorem IsMinOn.neg_deriv_zero_div_le_of_iteratedDeriv_two_le
    {φ : ℝ → ℝ} {b M αStar : ℝ}
    (hC2 : ContDiffOn ℝ 2 φ (Set.Icc (0 : ℝ) b))
    (h_deriv0 : deriv φ 0 < 0)
    (hM : 0 < M)
    (h_secondDeriv :
      ∀ α ∈ Set.Icc (0 : ℝ) b, iteratedDeriv 2 φ α ≤ M)
    (hαStar : αStar ∈ Set.Ioo (0 : ℝ) b)
    (h_min : IsMinOn φ (Set.Icc (0 : ℝ) b) αStar) :
    -deriv φ 0 / M ≤ αStar := by
  have hα0 : 0 < αStar := hαStar.1
  have hαb : αStar < b := hαStar.2
  have hsub : Icc (0 : ℝ) αStar ⊆ Icc (0 : ℝ) b := Icc_subset_Icc_right hαb.le
  have hDiff0 : DifferentiableAt ℝ φ 0 :=
    differentiableAt_of_deriv_ne_zero (ne_of_lt h_deriv0)
  have hnhds := Icc_mem_nhds hα0 hαb
  have hDiffAlpha : DifferentiableAt ℝ φ αStar :=
    (hC2.contDiffAt hnhds).differentiableAt (by norm_num)
  have hstationary : deriv φ αStar = 0 := (h_min.isLocalMin hnhds).deriv_eq_zero
  have hbound := (hC2.mono hsub).deriv_sub_le_mul_sub_of_iteratedDeriv_two_le
    hα0 hDiff0 hDiffAlpha (fun x hx => h_secondDeriv x (hsub ⟨hx.1.le, hx.2.le⟩))
  rw [hstationary, zero_sub, sub_zero] at hbound
  exact (div_le_iff₀ hM).2 (by simpa only [mul_comm] using hbound)
