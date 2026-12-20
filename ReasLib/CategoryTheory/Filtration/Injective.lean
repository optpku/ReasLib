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

public import ReasLib.CategoryTheory.Filtration.GradedPiece
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Filtered Injective Objects

This module isolates the property of a filtered object whose associated graded pieces are
injective.  It is deliberately stated for arbitrary filtered objects; finite-filtered and other
full-subcategory specializations should use this owner through their inclusion into
`FilteredObject`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory

namespace FilteredObject

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasCokernels C]

/-- A filtered object is filtered injective when every associated graded piece is injective. -/
class IsFilteredInjective (I : FilteredObject C ℤᵒᵖ) : Prop where
  /-- Every graded piece of a filtered-injective object is injective. -/
  injective (p : ℤ) : Injective ((FilteredObject.gr p).obj I)

attribute [instance] IsFilteredInjective.injective

/-- Filtered injectivity is detected by the integer graded pieces. -/
theorem isFilteredInjective_iff (I : FilteredObject C ℤᵒᵖ) :
    IsFilteredInjective I ↔ ∀ p : ℤ, Injective ((gr p).obj I) :=
  ⟨fun h => h.injective, fun h => ⟨h⟩⟩

end FilteredObject

end CategoryTheory
