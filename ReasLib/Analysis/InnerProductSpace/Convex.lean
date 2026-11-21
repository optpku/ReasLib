module

public import Mathlib.Analysis.InnerProductSpace.Convex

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
