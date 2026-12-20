/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.RecessionCone.Set
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Bornology.BoundedOperation
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity

/-!
# Adding a closed cone to a bounded set

In a real normed space, the Minkowski sum of a nonempty bounded set and a
closed pointed cone has that cone as its recession cone. Boundedness makes
the rescaled contribution of the bounded summand tend to zero. In particular,
the recession cone of a nonempty bounded set is the singleton zero.

## References

* R. Tyrrell Rockafellar, *Convex Analysis* (1970), Section 8.
-/

public section

open scoped Pointwise

/-- In a real normed vector space, the recession cone of the Minkowski sum of a
nonempty bounded set and a closed pointed cone is the given cone. -/
theorem recessionCone_add_eq_of_isBounded_of_isClosed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Set E) (C : PointedCone ℝ E) (hK_bounded : Bornology.IsBounded K)
    (hK_nonempty : K.Nonempty) (hC_closed : IsClosed (C : Set E)) :
    recessionCone ℝ (K + (C : Set E)) = (C : Set E) := by
  obtain ⟨x0, hx0K⟩ := hK_nonempty
  have hx0P : x0 ∈ K + (C : Set E) :=
    Set.mem_add.mpr ⟨x0, hx0K, 0, C.zero_mem, add_zero x0⟩
  ext r
  constructor
  · intro hr
    rw [mem_recessionCone_iff] at hr
    -- Normalize the cone part of each translate and use closedness to take its limit.
    have hdecomp :
        ∀ n : ℕ,
          ∃ y z,
            y ∈ K ∧ z ∈ C ∧ y + z = x0 + (((n : ℝ) + 1) • r) := by
      intro n
      have hxnr : x0 + (((n : ℝ) + 1) • r) ∈ K + (C : Set E) := by
        exact hr hx0P (((n : ℝ) + 1)) (by positivity)
      rcases Set.mem_add.mp hxnr with ⟨y, hy, z, hz, hsum⟩
      exact ⟨y, z, hy, hz, hsum⟩
    choose y z hyK hzC hsum using hdecomp
    let δ : ℕ → ℝ := fun n ↦ (((n : ℝ) + 1)⁻¹)
    let u : ℕ → E := fun n ↦ δ n • z n
    have hδ_nonneg : ∀ n : ℕ, 0 ≤ δ n := by
      intro n
      dsimp [δ]
      positivity
    have hu_mem : ∀ n : ℕ, u n ∈ C := by
      intro n
      -- Normalizing by a positive scalar keeps the cone component inside the cone.
      exact C.smul_mem (hδ_nonneg n) (hzC n)
    have hu_eq :
        ∀ n : ℕ, u n = r + δ n • (x0 - y n) := by
      intro n
      have hscale_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hz_eq : z n = x0 + (((n : ℝ) + 1) • r) - y n := by
        exact (eq_sub_iff_add_eq).2 (by simpa [add_comm] using hsum n)
      calc
        u n = δ n • (x0 + (((n : ℝ) + 1) • r) - y n) := by
          dsimp [u]
          rw [hz_eq]
        _ = δ n • (x0 + (((n : ℝ) + 1) • r)) - δ n • y n := by
          rw [smul_sub]
        _ = (δ n • x0 + δ n • (((n : ℝ) + 1) • r)) - δ n • y n := by
          rw [smul_add]
        _ = (δ n • x0 + r) - δ n • y n := by
          congr 1
          rw [smul_smul, inv_mul_cancel₀ hscale_ne, one_smul]
        _ = r + (δ n • x0 - δ n • y n) := by
          simp [sub_eq_add_neg, add_assoc, add_comm]
        _ = r + δ n • (x0 - y n) := by
          rw [smul_sub]
    have hdiff_bounded : Bornology.IsBounded (Set.range fun n : ℕ ↦ x0 - y n) := by
      -- The error terms stay in the difference of a singleton and the bounded summand.
      refine
        (isBounded_sub
          (show Bornology.IsBounded ({x0} : Set E) from Bornology.isBounded_singleton)
          hK_bounded).subset ?_
      intro v hv
      rcases hv with ⟨n, rfl⟩
      exact Set.sub_mem_sub (by simp) (hyK n)
    have hnorm_bounded :
        Filter.IsBoundedUnder (· ≤ ·) (Filter.atTop : Filter ℕ) (norm ∘ fun n : ℕ ↦ x0 - y n) := by
      obtain ⟨R, hR⟩ := hdiff_bounded.subset_closedBall (0 : E)
      refine Filter.isBoundedUnder_of ?_
      refine ⟨R, ?_⟩
      intro k
      have hmem : x0 - y k ∈ Set.range (fun j : ℕ ↦ x0 - y j) := Set.mem_range_self k
      have hball : x0 - y k ∈ Metric.closedBall (0 : E) R := hR hmem
      simpa [Metric.mem_closedBall, dist_eq_norm] using hball
    have hδ_tendsto : Filter.Tendsto δ (Filter.atTop : Filter ℕ) (nhds 0) := by
      simpa [δ, one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) (Filter.atTop : Filter ℕ) (nhds 0))
    have herr_tendsto :
        Filter.Tendsto (fun n : ℕ ↦ δ n • (x0 - y n)) (Filter.atTop : Filter ℕ) (nhds 0) :=
      NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded hδ_tendsto hnorm_bounded
    have hu_tendsto : Filter.Tendsto u (Filter.atTop : Filter ℕ) (nhds r) := by
      -- After normalization, the bounded error vanishes.
      have htarget :
          Filter.Tendsto (fun m : ℕ ↦ r + δ m • (x0 - y m)) (Filter.atTop : Filter ℕ) (nhds r) := by
        simpa using (tendsto_const_nhds.add herr_tendsto)
      refine Filter.Tendsto.congr' ?_ htarget
      exact Filter.Eventually.of_forall fun m ↦ (hu_eq m).symm
    -- Closedness of the cone lets the limit point return to the cone.
    exact hC_closed.mem_of_tendsto hu_tendsto (Filter.Eventually.of_forall hu_mem)
  · intro hr
    rw [mem_recessionCone_iff]
    intro x hx a ha
    rcases Set.mem_add.mp hx with ⟨y, hy, z, hz, rfl⟩
    exact Set.mem_add.mpr ⟨y, hy, z + a • r, C.add_mem hz (C.smul_mem ha hr),
      (add_assoc y z (a • r)).symm⟩

/-- A nonempty bounded set in a real normed space has only the zero recession direction. -/
theorem Bornology.IsBounded.recessionCone_eq_singleton_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK_bounded : Bornology.IsBounded K) (hK_nonempty : K.Nonempty) :
    recessionCone ℝ K = {0} := by
  let C : PointedCone ℝ E := PointedCone.ofSubmodule (⊥ : Submodule ℝ E)
  have hC : (C : Set E) = (0 : Set E) := rfl
  have hC_closed : IsClosed (C : Set E) := by
    change IsClosed ({0} : Set E)
    exact isClosed_singleton
  have h := recessionCone_add_eq_of_isBounded_of_isClosed K C hK_bounded hK_nonempty hC_closed
  rw [hC, add_zero] at h
  exact h
