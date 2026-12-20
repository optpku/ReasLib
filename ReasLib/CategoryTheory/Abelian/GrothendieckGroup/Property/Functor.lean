/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
-/

module

public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import ReasLib.CategoryTheory.Abelian.GrothendieckGroup.Property
public import ReasLib.CategoryTheory.GrothendieckGroup.Basic
public import ReasLib.CategoryTheory.ObjectProperty.Serre

/-! # Ambient and intrinsic Grothendieck groups of a full abelian subcategory -/

@[expose] public section

namespace CategoryTheory.ObjectProperty.GrothendieckGroup

variable {A : Type*} [Category* A] [Abelian A] (P : ObjectProperty A)
  [P.ContainsZero] [P.IsClosedUnderKernels] [P.IsClosedUnderCokernels]
  [P.IsClosedUnderFiniteProducts]

/-- For an exact full abelian subcategory the intrinsic short exact sequences
give precisely the ambient relations. -/
lemma relations_eq :
    relations P = AddSubgroup.closure (CategoryTheory.GrothendieckGroup.relations
      P.FullSubcategory) := by
  let := P.preservesFiniteLimits_ι
  let := P.preservesFiniteColimits_ι
  unfold relations
  congr 1
  ext x
  constructor
  · rintro ⟨⟨S, h⟩, rfl⟩
    exact .ofShortExact ((ShortExact.shortExact_map_iff P.ι).mp h)
  · rintro ⟨h⟩
    exact ⟨⟨_, (ShortExact.shortExact_map_iff P.ι).mpr h⟩, rfl⟩

/-- Comparing the group defined with ambient short exact sequences with the
Grothendieck group of the full abelian subcategory. -/
def equiv : P.GrothendieckGroup ≃+ CategoryTheory.GrothendieckGroup P.FullSubcategory :=
  QuotientAddGroup.quotientAddEquivOfEq (relations_eq P)

@[simp]
lemma equiv_of (X : P.FullSubcategory) :
    equiv P (of P X) = CategoryTheory.GrothendieckGroup.of X := rfl

@[simp]
lemma equiv_symm_of (X : P.FullSubcategory) :
    (equiv P).symm (CategoryTheory.GrothendieckGroup.of X) = of P X := rfl

end CategoryTheory.ObjectProperty.GrothendieckGroup
