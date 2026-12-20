/-
Source: https://github.com/lsernau/grh-lean
GRH compact, Copyright 2026 Anthropic, PBC. See LICENSES/GRH/NOTICE.
-/

import Mathlib.GroupTheory.Index

/-! Indices of products of subgroups with varying ambient groups. -/

set_option autoImplicit false

/-- The dependent version of `Subgroup.index_pi`. Infinite indices count as zero. -/
lemma Subgroup.index_pi_univ {I : Type*} {G : I → Type*} [Fintype I] [∀ i, Group (G i)]
    (H : ∀ i, Subgroup (G i)) :
    (Subgroup.pi Set.univ H).index = ∏ i, (H i).index := by
  simp_rw [Subgroup.index, ← Nat.card_pi]
  refine Nat.card_congr
    ((Quotient.congrRight (fun x y ↦ ?_)).trans (Setoid.piQuotientEquiv _).symm)
  rw [QuotientGroup.leftRel_pi]
