/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.Composition

/-!
# Finite support for open restriction of bivariant classes

This module re-exports bivariant composition and gives an internal
direct-sum lemma. A family with finite support determines an element of the
direct sum by summing over its nonzero indices. The lemma shows that each
coordinate recovers the value of the original family.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped DirectSum

noncomputable section

universe u v w x

namespace AlgebraicGeometry.BivariantClass.OpenRestriction

namespace Completion

private theorem directSum_mk_finite_apply
    {ι : Type*} {M : ι → Type*} [DecidableEq ι] [∀ i, AddCommMonoid (M i)]
    (c : ∀ i, M i) (hc : {i | c i ≠ 0}.Finite) (i : ι) :
    DirectSum.mk M hc.toFinset (fun j ↦ c j.1) i = c i := by
  by_cases hi : i ∈ hc.toFinset
  · exact DirectSum.mk_apply_of_mem hi
  · rw [DirectSum.mk_apply_of_notMem hi]
    exact (not_ne_iff.mp (by simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      using hi)).symm

end Completion

end AlgebraicGeometry.BivariantClass.OpenRestriction
