/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/GroupTheory/Index.lean
-/

module

public import Mathlib.GroupTheory.Index

/-! # Index of a subgroup -/

@[expose] public section

open Subgroup

/-- For subgroups `S₁ ≤ S₂` of `G` with `S₂` of finite index, the index of `S₁` inside `S₂`
equals `[G : S₁] / [G : S₂]`. -/
@[simp] theorem Subgroup.index_subgroupOf {G : Type*} [Group G] {S₁ S₂ : Subgroup G}
    [S₂.FiniteIndex] (hS : S₁ ≤ S₂) : (S₁.subgroupOf S₂).index = S₁.index / S₂.index := by
  change S₁.relIndex S₂ = _
  rw [← relIndex_mul_index hS, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (FiniteIndex.index_ne_zero (H := S₂)))]

/-- If `S₁ ≤ S₂` are subgroups of `G` with `S₁` of finite index and `[G : S₁] ≤ [G : S₂]`,
then `S₁ = S₂`. -/
theorem Subgroup.eq_of_le_of_index_le {G : Type*} [Group G] {S₁ S₂ : Subgroup G}
    [S₁.FiniteIndex] (hS : S₁ ≤ S₂) (hSi : S₁.index ≤ S₂.index) : S₁ = S₂ := by
  refine le_antisymm hS ?_
  have := finiteIndex_of_le hS
  replace hSi := le_antisymm hSi <| index_antitone hS
  rw [← subgroupOf_eq_top, ← index_eq_one, index_subgroupOf hS, hSi,
    Nat.div_self <| Nat.pos_of_ne_zero <| FiniteIndex.index_ne_zero (H := S₂)]
