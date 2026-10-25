/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Data.EReal.Operations

@[expose] public section

/-- The sum of two indexed suprema in `EReal` is the supremum of the sums over the
product of the two index types. -/
lemma EReal.iSup_add_eq_iSup_prod {α β : Type*} (u : α → EReal) (v : β → EReal) :
    (⨆ a, u a) + ⨆ b, v b = ⨆ p : α × β, u p.1 + v p.2 := by
  refine le_antisymm ?_ ?_
  · -- For the reverse inequality, approximate each `iSup` from below and choose matching
    -- witnesses in the product index.
    refine EReal.add_le_of_forall_lt ?_
    intro a ha b hb
    rcases lt_iSup_iff.mp ha with ⟨i, hi⟩
    rcases lt_iSup_iff.mp hb with ⟨j, hj⟩
    exact (add_le_add hi.le hj.le).trans (le_iSup_of_le (i, j) le_rfl)
  · -- The upper bound is the pointwise monotonicity of addition under `iSup`.
    refine iSup_le ?_
    intro p
    exact add_le_add (le_iSup u p.1) (le_iSup v p.2)

/-- Adding a finite real constant commutes with taking an indexed supremum in `EReal`. -/
lemma iSup_addRightEReal {ι : Sort*} (K : ℝ) (h : ι → EReal) :
    (⨆ i, h i + (K : EReal)) = (⨆ i, h i) + K := by
  let e : EReal ≃o EReal :=
    { toEquiv :=
        { toFun := fun x ↦ x + (K : EReal)
          invFun := fun x ↦ x - K
          left_inv := fun x ↦ EReal.add_sub_cancel_right
          right_inv := fun x ↦ EReal.sub_add_cancel }
      map_rel_iff' := by
        intro x y
        simpa using (EReal.addLECancellable_coe K).add_le_add_iff_right }
  -- Transport the supremum through the additive order isomorphism once.
  calc
    (⨆ i, h i + (K : EReal)) = ⨆ i, e (h i) := by
      rfl
    _ = e (⨆ i, h i) := by
      rw [← e.map_iSup]
    _ = (⨆ i, h i) + K := by
      rfl
