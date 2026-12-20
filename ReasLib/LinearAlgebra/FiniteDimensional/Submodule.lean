/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dimension witnesses for submodules

A pair of submodules whose dimensions sum to more than the ambient dimension has a nonzero
common vector. A one-dimensional submodule is spanned by a single nonzero vector.
-/

public section

open Module

namespace Submodule

variable {𝕜 E : Type*} [DivisionRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
variable [FiniteDimensional 𝕜 E]

/--
If two finite-dimensional subspaces have dimensions whose sum exceeds the ambient dimension, then
their intersection contains a nonzero vector.
-/
theorem exists_ne_zero_mem_inf_of_finrank_lt_add_finrank (U V : Submodule 𝕜 E)
    (h : finrank 𝕜 E < finrank 𝕜 U + finrank 𝕜 V) :
    ∃ x : E, x ∈ U ∧ x ∈ V ∧ x ≠ 0 := by
  have hne : U ⊓ V ≠ ⊥ := by
    intro hbot
    exact (not_le_of_gt h) (Submodule.finrank_add_finrank_le_of_disjoint
      (disjoint_iff.mpr hbot))
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff (U ⊓ V)).mp hne
  exact ⟨x, hx.1, hx.2, hx0⟩

/-- Every one-dimensional subspace has a nonzero vector that spans it. -/
theorem exists_span_singleton_eq_of_finrank_eq_one (U : Submodule 𝕜 E)
    (hU : finrank 𝕜 U = 1) :
    ∃ x : E, x ∈ U ∧ x ≠ 0 ∧ 𝕜 ∙ x = U := by
  have hU_ne : U ≠ ⊥ := by
    rw [← Submodule.one_le_finrank_iff, hU]
  obtain ⟨x, hxU, hx0⟩ := (Submodule.ne_bot_iff U).mp hU_ne
  have hspan_le : 𝕜 ∙ x ≤ U := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact hxU
  have hspan_eq : 𝕜 ∙ x = U :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [finrank_span_singleton hx0, hU])
  exact ⟨x, hxU, hx0, hspan_eq⟩

end Submodule
