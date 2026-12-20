/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Tactic.NormNum
import ReasLib.Analysis.InnerProductSpace.Quadratic

/-!
# Convexity of the norm in real inner product spaces

A strict convex combination of distinct vectors of equal norm has smaller
norm than either endpoint. In particular, a convex set lying on a sphere
has at most one point. The squared norm is uniformly convex with modulus
`r ↦ r ^ 2`, strictly convex, and strongly convex with constant `2`.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in
  Hilbert Spaces*, Chapters 2, 3, 8, and 10.
-/

public section

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If distinct vectors `x` and `y` in a real inner product space have the same norm, then for
`0 < α < 1` the convex combination `α • x + (1 - α) • y` has norm strictly less than `‖x‖`. -/
theorem norm_combo_lt_of_ne_of_norm_eq {x y : H} {α : ℝ}
    (hxy : x ≠ y) (hnorm : ‖x‖ = ‖y‖) (hα0 : 0 < α) (hα1 : α < 1) :
    ‖α • x + (1 - α) • y‖ < ‖x‖ := by
  refine norm_combo_lt_of_ne le_rfl hnorm.symm.le hxy hα0 (sub_pos.mpr hα1) ?_
  rw [add_comm α, sub_add_cancel]

namespace Convex

/-- A convex subset of a real inner product space on which the norm is constantly
`(β : ℝ)` is subsingleton. -/
theorem subsingleton_of_forall_norm_eq
    (C : Set H) (β : NNReal) (hC_convex : Convex ℝ C)
    (hC_norm : ∀ x ∈ C, ‖x‖ = (β : ℝ)) : C.Subsingleton := by
  intro x hx y hy
  by_contra hxy
  -- Convexity places the midpoint in `C`, so its norm is the common radius.
  have h_midpoint_eq : ‖midpoint ℝ x y‖ = (β : ℝ) :=
    hC_norm _ (hC_convex.midpoint_mem hx hy)
  have h_norm_eq : ‖x‖ = ‖y‖ := (hC_norm x hx).trans (hC_norm y hy).symm
  -- Distinct vectors of the same norm have a midpoint of strictly smaller norm.
  have h_midpoint_lt : ‖midpoint ℝ x y‖ < ‖x‖ := by
    rw [midpoint_eq_smul_add, invOf_eq_inv, inv_eq_one_div]
    exact (norm_midpoint_lt_iff h_norm_eq).2 hxy
  rw [h_midpoint_eq, hC_norm x hx] at h_midpoint_lt
  exact (lt_irrefl (β : ℝ)) h_midpoint_lt

/-- A nonempty convex subset of a real inner product space on which every point has norm
`(β : ℝ)` equals a singleton. -/
theorem exists_eq_singleton_of_forall_norm_eq
    (C : Set H) (β : NNReal) (hC_nonempty : C.Nonempty) (hC_convex : Convex ℝ C)
    (hC_norm : ∀ x ∈ C, ‖x‖ = (β : ℝ)) : ∃ z : H, C = {z} := by
  rcases hC_nonempty with ⟨z, hz⟩
  -- Any point of a subsingleton set determines the whole set.
  exact ⟨z, (subsingleton_of_forall_norm_eq C β hC_convex hC_norm).eq_singleton_of_mem hz⟩

end Convex

namespace InnerProductSpace

/-- On a real inner product space, the squared norm is uniformly convex on the whole space
with modulus `r ↦ r ^ 2`. -/
theorem uniformConvexOn_norm_sq :
    UniformConvexOn (Set.univ : Set H) (fun r : ℝ ↦ r ^ 2) (fun x : H ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b _ _ hab
  have hb_eq : b = 1 - a := by
    linarith
  rw [hb_eq]
  -- Express the affine-combination identity in subtraction form.
  have hgap :
      ‖a • x + (1 - a) • y‖ ^ 2 =
        a * ‖x‖ ^ 2 + (1 - a) * ‖y‖ ^ 2 - a * (1 - a) * ‖x - y‖ ^ 2 := by
    linarith [norm_sq_affine_combination x y a]
  simpa only [smul_eq_mul] using le_of_eq hgap

/-- The squared norm is strictly convex on the whole space of a real inner product space. -/
theorem strictConvexOn_norm_sq : StrictConvexOn ℝ Set.univ (fun x : H ↦ ‖x‖ ^ 2) := by
  refine uniformConvexOn_norm_sq.strictConvexOn ?_
  intro r hr
  exact sq_pos_of_ne_zero hr

end InnerProductSpace

/-- The squared norm is strongly convex with constant `2` on the whole of a real inner product
space, since the corresponding modulus of uniform convexity is `r ↦ r ^ 2`. -/
theorem norm_sq_strongConvexOn_univ :
    StrongConvexOn (Set.univ : Set H) (2 : ℝ) (fun x : H ↦ ‖x‖ ^ 2) := by
  have h : (2 : ℝ) / 2 = 1 := by norm_num
  simpa only [StrongConvexOn, h, one_mul] using
    (InnerProductSpace.uniformConvexOn_norm_sq (H := H))
