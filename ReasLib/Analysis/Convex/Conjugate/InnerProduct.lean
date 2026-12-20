/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.EReal.Operations
public import ReasLib.Analysis.Convex.EReal
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Ring

/-!
# Extended-real Fenchel conjugates on inner product spaces

The conjugate at a vector is the supremum of its inner products with primal
vectors minus the corresponding function values. This gives a Jensen-convex,
lower semicontinuous function for any extended-real input function, with no
properness hypothesis.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces* (2nd ed., 2017), Chapter 13.
-/

@[expose] public section

open scoped InnerProductSpace

universe u

namespace ERealFunction

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Fenchel conjugate of an extended-real-valued function on a real inner-product space
sends `u` to the supremum of `⟪x, u⟫ - f x` over all `x`. -/
noncomputable def conjugate (f : H → EReal) : H → EReal :=
  fun u ↦ ⨆ x : H, ((⟪x, u⟫_ℝ : ℝ) : EReal) - f x

scoped postfix:max "∗" => ERealFunction.conjugate

/-- Evaluating the conjugate rewrites it as the supremum of the affine defects
`x ↦ ⟪x, u⟫ - f x`. -/
@[simp] theorem conjugate_apply (f : H → EReal) (u : H) :
    f∗ u = ⨆ x : H, ((⟪x, u⟫_ℝ : ℝ) : EReal) - f x :=
  rfl

/-- The real translation `t ↦ t - c`, viewed as an extended-real-valued function,
is Jensen-convex and lower semicontinuous. -/
private theorem real_affine_mem_gamma (c : ℝ) :
    (fun t : ℝ ↦ ((t - c : ℝ) : EReal)) ∈ gamma ℝ := by
  rw [mem_gamma_iff]
  refine ⟨?_, ?_⟩
  · intro x y a ha0 ha1
    change ((a * x + (1 - a) * y - c : ℝ) : EReal) ≤
      (a : EReal) * ((x - c : ℝ) : EReal) + (1 - a : EReal) * ((y - c : ℝ) : EReal)
    rw [← EReal.coe_one, ← EReal.coe_sub, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
    exact le_of_eq <| congrArg (fun t : ℝ ↦ (t : EReal)) (by ring)
  · exact
      (continuous_coe_real_ereal.comp
        (continuous_id.sub (continuous_const : Continuous (fun _ : ℝ ↦ c)))).lowerSemicontinuous

/-- For a fixed `x`, the extended-real affine defect `u ↦ ⟪x, u⟫ - f x` is
Jensen-convex and lower semicontinuous, including when `f x` is infinite. -/
private theorem affineDefect_mem_gamma (f : H → EReal) (x : H) :
    (fun u : H ↦ ((⟪x, u⟫_ℝ : ℝ) : EReal) - f x) ∈ gamma H := by
  by_cases htop : f x = ⊤
  · have hbot_const : (fun _ : H ↦ (⊥ : EReal)) ∈ gamma H := by
      rw [mem_gamma_iff]
      refine ⟨?_, lowerSemicontinuous_const⟩
      intro y z a ha0 ha1
      exact bot_le
    simpa only [htop, EReal.sub_top] using hbot_const
  by_cases hbot : f x = ⊥
  · have htop_const : (fun _ : H ↦ (⊤ : EReal)) ∈ gamma H := by
      rw [mem_gamma_iff]
      refine ⟨?_, lowerSemicontinuous_const⟩
      intro y z a ha0 ha1
      change (⊤ : EReal) ≤ (a : EReal) * ⊤ + (1 - a : EReal) * ⊤
      rw [← EReal.coe_one, ← EReal.coe_sub]
      rcases eq_or_lt_of_le ha0 with h0 | ha_pos
      · simp [← h0]
      rcases eq_or_lt_of_le ha1 with h1 | ha_lt
      · simp [h1]
      rw [EReal.coe_mul_top_of_pos ha_pos, EReal.coe_mul_top_of_pos (sub_pos.mpr ha_lt)]
      simp
    simpa only [hbot, EReal.coe_sub_bot] using htop_const
  have hcomp :=
    mem_gamma_comp_continuousLinearMap
      (fun t : ℝ ↦ ((t - (f x).toReal : ℝ) : EReal))
      (innerSL ℝ x)
      (real_affine_mem_gamma (f x).toReal)
  have hrewrite :
      (fun u : H ↦ ((⟪x, u⟫_ℝ : ℝ) : EReal) - f x) =
        (fun t : ℝ ↦ ((t - (f x).toReal : ℝ) : EReal)) ∘ (innerSL ℝ x) := by
    funext u
    rw [Function.comp_apply, innerSL_apply_apply, EReal.coe_sub, EReal.coe_toReal htop hbot]
  rw [hrewrite]
  exact hcomp

/-- The Fenchel conjugate of any extended-real-valued function on a real inner-product space
belongs to `gamma H`, the set of Jensen-convex lower semicontinuous functions. It is the
pointwise supremum of the defects `u ↦ ⟪x, u⟫ - f x`, each of which is either constant
infinite or a continuous real affine functional viewed in `EReal`. -/
theorem conjugate_mem_gamma (f : H → EReal) :
    f∗ ∈ gamma H := by
  exact iSup_mem_gamma
    (fun x u ↦ ((⟪x, u⟫_ℝ : ℝ) : EReal) - f x)
    (affineDefect_mem_gamma f)

end ERealFunction
