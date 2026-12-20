/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Antichain

/-!
# Clutters

A clutter is a family of sets that is an antichain under inclusion.
`Clutter.IsClutterOn` includes the requirement that every member lie in a
specified finite ground set. For finite families over a finite type,
`Clutter.IsClutter` agrees with the version on the full ground set.

For a finite family with decidable equality on the elements, the antichain
condition is equivalent to both set differences being nonempty for each
pair of distinct members.
-/

public section

namespace Clutter

universe u

variable {α : Type u}

/-- A clutter on the finite ground set `E` is a family of finite subsets of `E` that is an antichain under inclusion. -/
structure IsClutterOn (E : Finset α) (S : Set (Finset α)) : Prop where
  /-- Every member of the clutter is contained in the ground set. -/
  subset_ground : ∀ s ∈ S, s ⊆ E
  /-- Distinct members of the clutter are incomparable under inclusion. -/
  antichain : IsAntichain (· ⊆ ·) S

/-- Build a clutter-on-ground-set witness from its ground-set and antichain properties. -/
def IsClutterOn.ofSubsetGroundAndAntichain
    {E : Finset α} {S : Set (Finset α)}
    (h_ground : ∀ s ∈ S, s ⊆ E)
    (h_antichain : IsAntichain (· ⊆ ·) S) :
    IsClutterOn E S :=
  ⟨h_ground, h_antichain⟩

/-- Unfolding specification for `IsClutterOn`. -/
theorem isClutterOn_iff
    {E : Finset α} {S : Set (Finset α)} :
    IsClutterOn E S ↔
      (∀ s ∈ S, s ⊆ E) ∧ IsAntichain (· ⊆ ·) S := by
  constructor
  · intro hS
    exact ⟨hS.subset_ground, hS.antichain⟩
  · rintro ⟨h_ground, h_antichain⟩
    exact IsClutterOn.ofSubsetGroundAndAntichain h_ground h_antichain

/-- A finite family of finite subsets of `α` is a clutter when it is an antichain under inclusion. -/
class IsClutter (S : Finset (Finset α)) : Prop where
  /-- Distinct members of a clutter are incomparable under inclusion. -/
  antichain : IsAntichain (· ⊆ ·) (S : Set (Finset α))

namespace IsClutter

/-- Build a clutter from the corresponding antichain condition. -/
theorem ofAntichain {S : Finset (Finset α)}
    (hS : IsAntichain (· ⊆ ·) (S : Set (Finset α))) : IsClutter S := ⟨hS⟩

/-- A clutter over a finite type is a clutter on the full finite ground set. -/
theorem toIsClutterOn [Fintype α] {S : Finset (Finset α)}
    (hS : IsClutter S) : IsClutterOn Finset.univ (S : Set (Finset α)) :=
  IsClutterOn.ofSubsetGroundAndAntichain (fun U _ ↦ Finset.subset_univ U) hS.antichain

end IsClutter

/-- The empty family of finite subsets is a clutter. -/
instance instIsClutterEmpty : IsClutter (∅ : Finset (Finset α)) :=
  IsClutter.ofAntichain <| by
    simpa only [Finset.coe_empty] using
      (IsAntichain.empty : IsAntichain (· ⊆ ·) (∅ : Set (Finset α)))

/-- A family is a clutter exactly when it is an antichain under inclusion. -/
theorem isClutter_iff_antichain (S : Finset (Finset α)) :
    IsClutter S ↔ IsAntichain (· ⊆ ·) (S : Set (Finset α)) := by
  exact ⟨fun hS ↦ hS.antichain, IsClutter.ofAntichain⟩

/-- A finite family is a clutter exactly when it is a clutter on the full ground set. -/
theorem isClutter_iff_isClutterOn_univ [Fintype α] (S : Finset (Finset α)) :
    IsClutter S ↔ IsClutterOn Finset.univ (S : Set (Finset α)) := by
  exact ⟨IsClutter.toIsClutterOn, fun hS ↦ IsClutter.ofAntichain hS.antichain⟩

/-- A family is a clutter exactly when distinct members have nonempty differences in both directions. -/
theorem isClutter_iff_pairwise_sdiff_nonempty [DecidableEq α] (S : Finset (Finset α)) :
    IsClutter S ↔ (S : Set (Finset α)).Pairwise
      (fun Si Sj ↦ (Si \ Sj).Nonempty ∧ (Sj \ Si).Nonempty) := by
  rw [isClutter_iff_antichain]
  constructor
  · intro hS Si hSi Sj hSj hne
    exact ⟨Finset.sdiff_nonempty.mpr (hS hSi hSj hne),
      Finset.sdiff_nonempty.mpr (hS hSj hSi hne.symm)⟩
  · intro hS Si hSi Sj hSj hne hsubset
    exact (Finset.sdiff_nonempty.mp (hS hSi hSj hne).1) hsubset

/-- A family is a clutter exactly when distinct members have nonempty differences in both directions. -/
theorem isClutter_iff [DecidableEq α] (S : Finset (Finset α)) :
    IsClutter S ↔ (∀ ⦃Si⦄, Si ∈ S → ∀ ⦃Sj⦄, Sj ∈ S → Si ≠ Sj →
      (Si \ Sj).Nonempty ∧ (Sj \ Si).Nonempty) := by
  simpa [Set.Pairwise] using isClutter_iff_pairwise_sdiff_nonempty S

end Clutter
