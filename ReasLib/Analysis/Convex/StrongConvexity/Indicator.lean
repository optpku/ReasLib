/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.StrongConvexity.QuadraticShift
public import ReasLib.Analysis.Convex.Distance

/-!
# Strong convexity of a squared norm with an indicator

On a convex subset of a real inner-product space, half the squared norm is
strongly convex with modulus one. Adding the extended-real indicator of
the subset gives the corresponding whole-space function, with the same
modulus and value `+∞` outside the subset.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 5.
-/

@[expose] public section

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a convex set `C` in a real inner product space, adding its extended indicator to
half the squared norm gives a `1`-strongly convex extended-real-valued function. -/
theorem half_squared_norm_add_indicator_is_one_strongly_convex_function
    (C : Set E) (hC : Convex ℝ C) :
    is_strongly_convex_function
      (fun x : E ↦ ((‖x‖ ^ (2 : ℕ) / 2 : ℝ) : EReal) + (δ_ C) x)
      1 := by
  refine
    (is_strongly_convex_function_iff_sub_half_sigma_norm_sq_is_convex
      (fun x : E ↦ ((‖x‖ ^ (2 : ℕ) / 2 : ℝ) : EReal) + (δ_ C) x)
      1
      (by norm_num)
      ?_).2 ?_
  · intro x
    change (((‖x‖ ^ (2 : ℕ) / 2 : ℝ) : EReal) + (δ_ C) x) ≠ ⊥
    by_cases hx : x ∈ C
    · rw [extendedIndicator_of_mem hx]
      simp
    · rw [extendedIndicator_of_not_mem hx]
      rw [EReal.coe_add_top]
      simp
  · have hsub :
        (fun x : E ↦
          (((‖x‖ ^ (2 : ℕ) / 2 : ℝ) : EReal) + (δ_ C) x) -
            ((((1 : ℝ) / 2) * ‖x‖ ^ (2 : ℕ) : ℝ) : EReal)) = δ_ C := by
      funext x
      change
        (((‖x‖ ^ (2 : ℕ) / 2 : ℝ) : EReal) + (δ_ C) x) -
            ((((1 : ℝ) / 2) * ‖x‖ ^ (2 : ℕ) : ℝ) : EReal) =
          (δ_ C) x
      by_cases hx : x ∈ C
      · rw [extendedIndicator_of_mem hx]
        rw [add_zero]
        have hhalf : ‖x‖ ^ (2 : ℕ) / 2 = (1 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ) := by
          ring
        rw [hhalf, ← EReal.coe_sub]
        simp
      · rw [extendedIndicator_of_not_mem hx]
        rw [EReal.coe_add_top]
        simpa using EReal.top_sub_coe ((1 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ))
    rw [hsub]
    exact extendedIndicator_isConvexFunction_of_convex C hC

/-- On a convex set in a real inner product space, the half squared norm is
`1`-strongly convex in the `StrongConvexOn` formulation. -/
theorem half_squared_norm_is_one_strongly_convex_on
    (C : Set E) (hC : Convex ℝ C) :
    StrongConvexOn C 1 (fun x : E ↦ ‖x‖ ^ (2 : ℕ) / 2) := by
  rw [strongConvexOn_iff_convex]
  have hconst : ConvexOn ℝ C (fun _ : E ↦ (0 : ℝ)) := convexOn_const (0 : ℝ) hC
  convert hconst using 1
  funext x
  ring

end
