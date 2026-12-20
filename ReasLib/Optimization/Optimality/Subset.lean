/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Set.Image
public import Mathlib.Order.Bounds.Defs

/-!
# Restricting a set while retaining a maximum

For an objective with values in a preorder, a subset that contains a maximizer
on the original set has the same greatest attained value. The lemmas express this
using the greatest element of the image and allow the value to be given separately.
-/

public section

/-- A greatest attained value on a larger set remains greatest on a subset containing
the point attaining it. -/
theorem mem_and_isGreatest_image_subset
    {α β : Type*} [Preorder β]
    (P S : Set α) (f : α → β) (x : α)
    (h_subset : S ⊆ P)
    (h_greatest : IsGreatest (f '' P) (f x))
    (h_mem : x ∈ S) :
    x ∈ S ∧ IsGreatest (f '' S) (f x) := by
  refine ⟨h_mem, ?_⟩
  refine ⟨⟨x, h_mem, rfl⟩, ?_⟩
  rintro _ ⟨y, hyS, rfl⟩
  exact h_greatest.2 ⟨y, h_subset hyS, rfl⟩

/-- Restricting a set while retaining a greatest point preserves the greatest
attained value of the image. -/
theorem isGreatest_image_subset
    {α β : Type*} [Preorder β]
    (P S : Set α) (f : α → β) (x : α)
    (h_subset : S ⊆ P)
    (h_greatest : IsGreatest (f '' P) (f x))
    (h_mem : x ∈ S) :
    IsGreatest (f '' S) (f x) :=
  (mem_and_isGreatest_image_subset P S f x h_subset h_greatest h_mem).2

/-- If a retained greatest point has value `z`, then `z` is the greatest
attained value on the restricted image. -/
theorem isGreatest_image_subset_eq
    {α β : Type*} [Preorder β]
    (P S : Set α) (f : α → β) (x : α) (z : β)
    (h_subset : S ⊆ P)
    (h_greatest : IsGreatest (f '' P) (f x))
    (h_mem : x ∈ S)
    (hz : z = f x) :
    IsGreatest (f '' S) z := by
  simpa [hz] using isGreatest_image_subset P S f x h_subset h_greatest h_mem
