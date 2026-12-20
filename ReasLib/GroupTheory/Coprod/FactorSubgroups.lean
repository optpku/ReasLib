/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.GroupTheory.Coprod.Basic

/-!
# The factor subgroups of a free product

The images of the two canonical injections into a free product of groups
intersect only in the identity. The module expresses this as disjointness
of the two range subgroups.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Chapter 4.
-/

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
