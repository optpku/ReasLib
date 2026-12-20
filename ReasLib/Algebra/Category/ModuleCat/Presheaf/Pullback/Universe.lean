/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.GrothendieckLarge

/-!
# Pullback of module presheaves in a bounded section universe

Free represented modules and their cokernel presentations construct left adjoints
without identifying the coefficient, section, or indexing universes.
-/

@[expose] public section

open CategoryTheory Limits Opposite Functor

noncomputable section

universe uC vC uD vD r w

namespace PresheafOfModules.UniversePullback

section Presentation

variable {C : Type uC} [Category.{vC} C] {R : Cᵒᵖ ⥤ RingCat.{r}}
  [UnivLE.{uC, w}] [UnivLE.{max vC r, w}]

/-- Sections indexed by source objects form a small type in the section universe. -/
private instance smallElements (M : PresheafOfModules.{w} R) : Small.{w} M.Elements := by
  refine small_of_surjective.{w} (α := Σ X : Cᵒᵖ, M.obj X)
    (f := fun x ↦ M.elementsMk x.1 x.2) ?_
  intro x
  exact ⟨⟨x.obj, x.val⟩, rfl⟩

end Presentation

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {F : C ⥤ D} {R : Dᵒᵖ ⥤ RingCat.{r}} {S : Cᵒᵖ ⥤ RingCat.{r}}
  [UnivLE.{uC, w}] [UnivLE.{max vC r, w}] [UnivLE.{max vD r, w}]
  (φ : S ⟶ F.op ⋙ R)

end PresheafOfModules.UniversePullback
