/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import ReasLib.Analysis.MetricSpace.Bounded
public import ReasLib.Analysis.InnerProductSpace.WeakSequentialCompactness
import ReasLib.Analysis.InnerProductSpace.WeakTopology
import Mathlib.Tactic.Ring

/-!
# Opial's lemma for weak convergence

If the distances from a sequence to two points converge, its inner products
with the difference of those points converge. This implies uniqueness of
weak subsequential limits in a set to whose points all distances converge.

In a real Hilbert space, Opial's lemma gives weak convergence to a point of a
nonempty set when all distances to points of the set converge and every weak
subsequential limit belongs to the set.

## References

* Heinz H. Bauschke and Patrick L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert Spaces*, Chapter 2.
-/

public section

open Filter
open scoped Topology

universe u

variable {H : Type u}

/-- If the distances from a sequence to each point of `C` converge, then for any
`y, z ∈ C` its inner products with `y - z` converge. -/
lemma inner_tendsto_of_tendsto_dist_to_two_points [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {C : Set H} {x : ℕ → H}
    (hdist : ∀ w ∈ C, ∃ l : ℝ, Tendsto (fun n ↦ ‖x n - w‖) atTop (𝓝 l))
    {y z : H} (hy : y ∈ C) (hz : z ∈ C) :
    ∃ l : ℝ, Tendsto (fun n ↦ inner ℝ (x n) (y - z)) atTop (𝓝 l) := by
  rcases hdist y hy with ⟨ly, hly⟩
  rcases hdist z hz with ⟨lz, hlz⟩
  refine ⟨(lz ^ 2 - ly ^ 2 + ‖y‖ ^ 2 - ‖z‖ ^ 2) / 2, ?_⟩
  have hTwoInnerEq :
      (fun n ↦ 2 * inner ℝ (x n) (y - z)) =
        (fun n ↦ ‖x n - z‖ ^ 2 - ‖x n - y‖ ^ 2 + ‖y‖ ^ 2 - ‖z‖ ^ 2) := by
    funext n
    -- Expand both squared distances and collect the inner-product terms.
    rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_right]
    ring_nf
  have hTwoInner :
      Tendsto (fun n ↦ 2 * inner ℝ (x n) (y - z)) atTop
        (𝓝 (lz ^ 2 - ly ^ 2 + ‖y‖ ^ 2 - ‖z‖ ^ 2)) := by
    rw [hTwoInnerEq]
    have hConst :
        Tendsto (fun _ : ℕ ↦ ‖y‖ ^ 2 - ‖z‖ ^ 2) atTop (𝓝 (‖y‖ ^ 2 - ‖z‖ ^ 2)) :=
      tendsto_const_nhds
    -- The polarization identity writes the coordinate as a linear combination of convergent
    -- squared-distance sequences.
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      ((hlz.pow 2).sub (hly.pow 2)).add hConst
  have hHalf :
      Tendsto (fun n ↦ (1 / 2 : ℝ) * (2 * inner ℝ (x n) (y - z))) atTop
        (𝓝 ((1 / 2 : ℝ) * (lz ^ 2 - ly ^ 2 + ‖y‖ ^ 2 - ‖z‖ ^ 2))) :=
    hTwoInner.const_mul (1 / 2 : ℝ)
  -- Dividing the convergent double-inner-product sequence by `2` gives the desired limit.
  convert hHalf using 1 <;> ring_nf

/-- If distances to each point of `C` converge and every weak subsequential limit belongs
to `C`, then any two weak subsequential limits coincide. -/
lemma WeakSpace.subseq_limits_eq_of_tendsto_dist [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {C : Set H} {x : ℕ → H}
    (hdist : ∀ w ∈ C, ∃ l : ℝ, Tendsto (fun n ↦ ‖x n - w‖) atTop (𝓝 l))
    (hcluster :
      ∀ w : H,
        HasSubsequenceTendstoTo (fun n ↦ toWeakSpace ℝ H (x n)) (toWeakSpace ℝ H w) → w ∈ C)
    {y z : H}
    (hy : HasSubsequenceTendstoTo (fun n ↦ toWeakSpace ℝ H (x n)) (toWeakSpace ℝ H y))
    (hz : HasSubsequenceTendstoTo (fun n ↦ toWeakSpace ℝ H (x n)) (toWeakSpace ℝ H z)) :
    y = z := by
  have hyC : y ∈ C := hcluster y hy
  have hzC : z ∈ C := hcluster z hz
  rcases inner_tendsto_of_tendsto_dist_to_two_points hdist hyC hzC with ⟨l, hl⟩
  rcases hy with ⟨φ, hφ, hφ_tendsto⟩
  rcases hz with ⟨ψ, hψ, hψ_tendsto⟩
  have hφ_limit :
      Tendsto (fun n ↦ inner ℝ (x (φ n)) (y - z)) atTop (𝓝 (inner ℝ y (y - z))) := by
    -- Weak convergence of the `φ`-subsequence controls the coordinate against `y - z`.
    simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using
      (weakSpace_continuous_inner_right (y - z)).tendsto (toWeakSpace ℝ H y) |>.comp
        hφ_tendsto
  have hψ_limit :
      Tendsto (fun n ↦ inner ℝ (x (ψ n)) (y - z)) atTop (𝓝 (inner ℝ z (y - z))) := by
    -- The same coordinate along the `ψ`-subsequence converges to the corresponding `z`-value.
    simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using
      (weakSpace_continuous_inner_right (y - z)).tendsto (toWeakSpace ℝ H z) |>.comp
        hψ_tendsto
  have hy_limit_eq : inner ℝ y (y - z) = l := by
    exact tendsto_nhds_unique hφ_limit (hl.comp hφ.tendsto_atTop)
  have hz_limit_eq : inner ℝ z (y - z) = l := by
    exact tendsto_nhds_unique hψ_limit (hl.comp hψ.tendsto_atTop)
  have hzero_sq : ‖y - z‖ ^ 2 = 0 := by
    -- The two subsequential limits agree, so the self-inner-product of `y - z` vanishes.
    calc
      ‖y - z‖ ^ 2 = inner ℝ (y - z) (y - z) := by rw [real_inner_self_eq_norm_sq]
      _ = inner ℝ y (y - z) - inner ℝ z (y - z) := by rw [inner_sub_left]
      _ = 0 := by rw [hy_limit_eq, hz_limit_eq, sub_self]
  have hzero : ‖y - z‖ = 0 := sq_eq_zero_iff.mp hzero_sq
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Opial’s lemma. If a sequence in a real Hilbert space has convergent distances to each
point of a nonempty set `C` and all its weak subsequential limits belong to `C`, then it
converges weakly to a point of `C`. -/
-- Proof sketch: first use nonemptiness of `C` and convergence of one distance sequence to deduce
-- that `x` is bounded. Then apply weak sequential compactness to obtain a weakly convergent
-- subsequence. The cluster-point hypothesis puts every weak sequential cluster point in `C`, and
-- the convergence of all distance sequences on `C` gives uniqueness of such cluster points by the
-- standard polarization identity. Finally conclude that the whole sequence converges weakly to that
-- unique cluster point.
theorem opial_lemma [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {C : Set H} (hC : C.Nonempty) (x : ℕ → H)
    (hdist : ∀ z ∈ C, ∃ l : ℝ, Tendsto (fun n ↦ ‖x n - z‖) atTop (𝓝 l))
    (hcluster :
      ∀ z : H,
        HasSubsequenceTendstoTo (fun n ↦ toWeakSpace ℝ H (x n)) (toWeakSpace ℝ H z) → z ∈ C) :
    ∃ z ∈ C, Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H z)) := by
  rcases hC with ⟨z₀, hz₀⟩
  have hx_bounded : Bornology.IsBounded (Set.range x) := by
    exact bounded_range_of_convergent_distance_to_point (hdist z₀ hz₀)
  have hx_unique :
      ∀ y z : H,
        HasSubsequenceTendstoTo (fun n ↦ toWeakSpace ℝ H (x n)) (toWeakSpace ℝ H y) →
        HasSubsequenceTendstoTo (fun n ↦ toWeakSpace ℝ H (x n)) (toWeakSpace ℝ H z) →
        y = z := by
    intro y z hy hz
    exact WeakSpace.subseq_limits_eq_of_tendsto_dist hdist hcluster hy hz
  rcases
      (WeakSpace.exists_tendsto_iff_bounded_and_subseq_limits_eq x).2
        ⟨hx_bounded, hx_unique⟩ with
    ⟨z, hz⟩
  have hz_cluster :
      HasSubsequenceTendstoTo (fun n ↦ toWeakSpace ℝ H (x n)) (toWeakSpace ℝ H z) := by
    exact ⟨id, strictMono_id, by simpa using hz⟩
  exact ⟨z, hcluster z hz_cluster, hz⟩

end
