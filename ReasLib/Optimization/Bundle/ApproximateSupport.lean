/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! # Uniform bounds and certificates for approximate affine supports -/

public section

open Metric

namespace BundleDirections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ}

/-- Slopes of approximate affine supports with uniformly bounded error are
bounded at bounded base points. Trial points where the cuts originate may be
arbitrarily far away. -/
theorem bounded_supports [FiniteDimensional ℝ E] (hf : Continuous f)
    {S : Set E} (hs : Bornology.IsBounded S) (b : ℝ) :
    ∃ C : ℝ, ∀ x ∈ S, ∀ g : E,
      (∀ z, f x - b + inner ℝ g (z - x) ≤ f z) → ‖g‖ ≤ C := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hs
  have hk := isCompact_closedBall (0 : E) (R + 1)
  obtain ⟨u, hu⟩ := hk.bddAbove_image hf.continuousOn
  obtain ⟨l, hl⟩ := hk.bddBelow_image hf.continuousOn
  refine ⟨max 0 (u - l + b), ?_⟩
  intro x hx g hg
  by_cases hz : ‖g‖ = 0
  · exact hz.le.trans (le_max_left _ _)
  let w := ‖g‖⁻¹ • g
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hz]
  have he : inner ℝ g w = ‖g‖ := by
    unfold w
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hz, one_mul]
  have hm : l ≤ f x := hl (Set.mem_image_of_mem f (show x ∈ closedBall (0 : E) (R + 1) by
    rw [mem_closedBall, dist_zero_right]
    linarith [hR x hx]))
  have hp : f (x + w) ≤ u := hu (Set.mem_image_of_mem f (by
    rw [mem_closedBall, dist_zero_right]
    exact (norm_add_le _ _).trans (add_le_add (hR x hx) hw.le)))
  have hi := hg (x + w)
  rw [add_sub_cancel_left, he] at hi
  exact le_trans (by linarith) (le_max_right _ _)

/-- An aggregate of valid affine supports bounds the objective gap in terms
of its exact weighted slack, its norm and the distance to a comparison point. -/
theorem gap_le {ι : Type*} [Fintype ι] {a e : ι → ℝ} {g : ι → E} {x : E}
    (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1)
    (hc : ∀ i z, f x - e i + inner ℝ (g i) (z - x) ≤ f z) (z : E) :
    f x ≤ f z + (∑ i, a i * e i) + ‖∑ i, a i • g i‖ * ‖x - z‖ := by
  have hi : ∑ i, a i * (f x - e i + inner ℝ (g i) (z - x)) ≤ ∑ i, a i * f z :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i z) (ha i)
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hs, one_mul] at hi
  have hb := real_inner_le_norm (∑ i, a i • g i) (x - z)
  rw [show x - z = -(z - x) by abel, inner_neg_right, norm_neg, sum_inner] at hb
  simp only [real_inner_smul_left] at hb
  rw [norm_sub_rev x z]
  linarith

end BundleDirections
