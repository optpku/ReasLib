/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@cdaedff51aa8473d10341ae5afb27386db4d11c1:ReasBook/Books/ProbabilityTheory_Klenke_2020/README.md (formalization contributor).
-/

module

public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Tactic.NormNum

/-!
# Finitely supported sequences in ℓ²

The finitely supported real sequences form a dense subspace of ℓ², with squared
norm given by the sum of the squared entries on the support. Truncation to the
first `N` entries takes values in this subspace, and the truncations converge in
ℓ² to the original sequence as `N` tends to infinity.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 25.
-/

public section

open Filter
open scoped BigOperators ENNReal Topology lp

namespace lp

noncomputable section

/-- The subspace `ℓ^f ⊆ ℓ²(ℕ, ℝ)` of finitely supported sequences. -/
@[expose] def finitelySupportedL2 : Submodule ℝ ℓ²(ℕ, ℝ) where
  carrier := { h | Function.HasFiniteSupport h }
  zero_mem' := by
    change (Function.support (0 : ℕ → ℝ)).Finite
    simp
  add_mem' := by
    intro h g hh hg
    exact (hh.union hg).subset (Function.support_add h g)
  smul_mem' := by
    intro c h hh
    exact hh.subset (Function.support_const_smul_subset c h)

/-- A real ℓ² vector belongs to the finite-support submodule exactly when its support is finite. -/
theorem mem_finitelySupportedL2 {h : ℓ²(ℕ, ℝ)} :
    h ∈ finitelySupportedL2 ↔ Function.HasFiniteSupport h :=
  Iff.rfl

private theorem finiteSupport_sum_single_mem (f : ℓ²(ℕ, ℝ)) (s : Finset ℕ) :
    Function.HasFiniteSupport (∑ i ∈ s, lp.single 2 i (f i) : ℓ²(ℕ, ℝ)) := by
  refine (Set.toFinite (↑s : Set ℕ)).subset ?_
  rw [Function.support_subset_iff']
  intro n hn
  rw [lp.coeFn_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero ?_
  intro i hi
  have hni : n ≠ i := by
    intro h
    apply hn
    simpa [h] using hi
  simp [lp.single_apply, hni]

/-- The inclusion of finitely supported sequences into real ℓ² has dense range. -/
theorem denseRange_finitelySupportedL2 :
    DenseRange (finitelySupportedL2.subtypeₗᵢ : finitelySupportedL2 → ℓ²(ℕ, ℝ)) := by
  intro f
  refine mem_closure_of_tendsto (lp.hasSum_single ENNReal.ofNat_ne_top f) ?_
  refine Filter.Eventually.of_forall ?_
  intro s
  refine ⟨⟨∑ i ∈ s, lp.single 2 i (f i), finiteSupport_sum_single_mem f s⟩, rfl⟩

/-- The squared `ℓ²` norm of a finitely supported sequence is the finite sum of
the squared nonzero coordinates. -/
theorem finitelySupportedL2_norm_sq (h : finitelySupportedL2) :
    ‖(h : ℓ²(ℕ, ℝ))‖ ^ 2 = ∑ n ∈ h.2.toFinset, ((h : ℓ²(ℕ, ℝ)) n) ^ 2 := by
  -- Proof comment: reduce the `ℓ²` norm square to the defining `tsum`, then collapse the `tsum`
  -- to the finite support of `h`.
  have hsupport :
      Function.support (fun n ↦ ‖((h : ℓ²(ℕ, ℝ)) n)‖ ^ (2 : ℝ)) ⊆
        Function.support (h : ℓ²(ℕ, ℝ)) := by
    intro n hn
    by_contra hzero
    have hz : ((h : ℓ²(ℕ, ℝ)) n) = 0 := by
      simpa [Function.mem_support] using hzero
    apply hn
    simp [hz]
  have hfinite :
      (Function.support fun n ↦ ‖((h : ℓ²(ℕ, ℝ)) n)‖ ^ (2 : ℝ)).Finite :=
    h.2.subset hsupport
  calc
    ‖(h : ℓ²(ℕ, ℝ))‖ ^ 2
        = ∑' n, ‖((h : ℓ²(ℕ, ℝ)) n)‖ ^ (2 : ℝ) := by
            simpa using
              (lp.norm_rpow_eq_tsum (E := fun _ : ℕ ↦ ℝ) (p := 2) (by norm_num)
                (h : ℓ²(ℕ, ℝ)))
    _ = ∑ᶠ n, ‖((h : ℓ²(ℕ, ℝ)) n)‖ ^ (2 : ℝ) := by
          rw [tsum_eq_finsum hfinite]
    _ = ∑ n ∈ h.2.toFinset, ‖((h : ℓ²(ℕ, ℝ)) n)‖ ^ (2 : ℝ) := by
          rw [finsum_eq_sum_of_support_subset _ fun n hn ↦ h.2.mem_toFinset.2 (hsupport hn)]
    _ = ∑ n ∈ h.2.toFinset, ((h : ℓ²(ℕ, ℝ)) n) ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro n hn
          simp [sq_abs]

/-- The canonical truncation of `h ∈ ℓ²(ℕ, ℝ)` to the first `N`
coordinates lives in `ℓ^f`. -/
def truncateL2 (h : ℓ²(ℕ, ℝ)) (N : ℕ) : finitelySupportedL2 :=
  ⟨∑ i ∈ Finset.range N, lp.single 2 i (h i), finiteSupport_sum_single_mem h (Finset.range N)⟩

/-- The `N`-th truncation keeps exactly the coordinates with index
`< N`. -/
theorem truncateL2_apply (h : ℓ²(ℕ, ℝ)) (N n : ℕ) :
    (((truncateL2 h N : finitelySupportedL2) : ℓ²(ℕ, ℝ)) n) = if n < N then h n else 0 := by
  -- Proof comment: evaluate the finite sum of `lp.single` vectors at the coordinate `n`.
  dsimp [truncateL2]
  rw [lp.coeFn_sum, Finset.sum_apply]
  by_cases hn : n < N
  · rw [ite_eq_left hn]
    have hn_mem : n ∈ Finset.range N := Finset.mem_range.2 hn
    rw [Finset.sum_eq_single_of_mem n hn_mem]
    · exact lp.single_apply_self _ _ _
    · intro i _ hi
      exact lp.single_apply_ne _ _ _ hi.symm
  · rw [ite_eq_right hn]
    refine Finset.sum_eq_zero ?_
    intro i hi
    have hni : n ≠ i := by
      intro hEq
      apply hn
      simpa [hEq] using (Finset.mem_range.1 hi)
    simp [lp.single_apply, hni]

/-- The support of the `N`-th truncation is contained in
`Finset.range N`. -/
theorem support_truncateL2_subset_range (h : ℓ²(ℕ, ℝ)) (N : ℕ) :
    Function.support ((truncateL2 h N : finitelySupportedL2) : ℓ²(ℕ, ℝ)) ⊆ Finset.range N := by
  -- Proof comment: outside `Finset.range N`, the projection formula for the truncation is zero.
  rw [Function.support_subset_iff']
  intro n hn
  rw [truncateL2_apply]
  split_ifs with hlt
  · exact False.elim <| hn (Finset.mem_range.2 hlt)
  · rfl

/-- The canonical truncations converge to `h` in `ℓ²(ℕ, ℝ)`. -/
theorem tendsto_truncateL2 (h : ℓ²(ℕ, ℝ)) :
    Tendsto (fun N ↦ ((truncateL2 h N : finitelySupportedL2) : ℓ²(ℕ, ℝ))) atTop (𝓝 h) := by
  -- Proof comment: the truncations are exactly the standard partial sums of the canonical
  -- `lp.single` expansion of an `ℓ²` vector.
  simpa [truncateL2] using (lp.hasSum_single ENNReal.ofNat_ne_top h).tendsto_sum_nat

end

end lp
