/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bounded slopes of affine lower supports

A continuous real function admits a common bound on the norms of affine
supports touching it on a compact set. The ambient normed space can be
infinite dimensional. Convexity and existence of a support are unnecessary.
-/

public section

open Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every linear part of a global affine lower support at a point of a compact
set has bounded norm. -/
theorem IsCompact.exists_bound_affine_support {s : Set E} (hs : IsCompact s)
    {f : E → ℝ} (hf : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ s, ∀ g : E →L[ℝ] ℝ,
      (∀ y, f x + g (y - x) ≤ f y) → ‖g‖ ≤ C := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp (hs.image hf).isBounded
  let B := |R| + 1
  have hB : 0 < B := by unfold B; positivity
  have hsub : s ⊆ {y | ‖f y‖ < B} := by
    intro y hy
    exact (hR _ ⟨y, hy, rfl⟩).trans_lt ((le_abs_self R).trans_lt
      (lt_add_of_pos_right _ zero_lt_one))
  obtain ⟨r, hr, h⟩ := hs.exists_cthickening_subset_open
    (isOpen_lt hf.norm continuous_const) hsub
  refine ⟨2 * B / r, by positivity, ?_⟩
  intro x hx g hg
  have hx' := abs_lt.mp (show |f x| < B by simpa only [Real.norm_eq_abs] using
    (show ‖f x‖ < B from hsub hx))
  have upper (v : E) : g v ≤ 2 * B / r * ‖v‖ := by
    by_cases hv : v = 0
    · simp [hv]
    have hvp := norm_pos_iff.mpr hv
    let t := r / ‖v‖
    have ht := div_pos hr hvp
    have hdist : dist (x + t • v) x ≤ r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
        div_mul_cancel₀ _ hvp.ne']
    have hu : ‖f (x + t • v)‖ < B :=
      h (mem_cthickening_of_dist_le _ _ _ _ hx hdist)
    have hv' := hg (x + t • v)
    rw [add_sub_cancel_left, map_smul, smul_eq_mul] at hv'
    rw [div_mul_eq_mul_div, le_div_iff₀ hr]
    have ht' : r / ‖v‖ * g v ≤ 2 * B := by
      have hlt := (le_abs_self _).trans_lt (show |f (x + t • v)| < B by
        rwa [Real.norm_eq_abs] at hu)
      change f x + r / ‖v‖ * g v ≤ _ at hv'
      linarith only [hx'.1, hv', hlt]
    rw [div_mul_eq_mul_div, div_le_iff₀ hvp, mul_comm r] at ht'
    exact ht'
  refine g.opNorm_le_bound (by positivity) fun v => ?_
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨neg_le.mp (by simpa using upper (-v)), upper v⟩
