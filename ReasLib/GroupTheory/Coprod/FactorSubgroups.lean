module

public import Mathlib.GroupTheory.Coprod.Basic

public section

universe u v

open scoped Monoid.Coprod

namespace Monoid.Coprod

/-- The ranges of the two canonical injections into the free product of groups intersect
trivially. -/
theorem range_inl_disjoint_range_inr {A : Type u} {B : Type v} [Group A] [Group B] :
    Disjoint ((inl : A →* A ∗ B).range) ((inr : B →* A ∗ B).range) := by
  rw [Subgroup.disjoint_def]
  rintro x ⟨a, rfl⟩ ⟨b, hb⟩
  have ha : a = 1 := by
    simpa only [fst_apply_inl, fst_apply_inr] using
      congrArg (fst : A ∗ B →* A) hb.symm
  simp [ha]

end Monoid.Coprod
