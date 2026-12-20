/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Adjunction.BaseChange
public import ReasLib.CategoryTheory.Monoidal.Closed.Functoriality
public import ReasLib.CategoryTheory.Monoidal.Closed.PullbackComparison
public import ReasLib.CategoryTheory.Monoidal.Closed.OplaxMonoidal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Base change for internal Homs

Given a square of left adjoints and a tensor comparison for the horizontal pullback, the right
mate of the square applied to an internal Hom can be followed by the pullback/internal-Hom
comparison.  This is the categorical owner of the derived internal-Hom base-change map; geometric
and derived models only supply the six functors and their adjunctions.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open CategoryTheory.MonoidalClosed

noncomputable section

universe u₁ u₂ u₃ u₄ v₁ v₂ v₃ v₄

namespace CategoryTheory.Adjunction.InternalHomBaseChange

variable {C : Type u₁} [Category.{v₁} C]
variable {C' : Type u₂} [Category.{v₂} C']
variable {D : Type u₃} [Category.{v₃} D]
variable {D' : Type u₄} [Category.{v₄} D']

variable [MonoidalCategory C] [BraidedCategory C]
variable [MonoidalCategory C'] [BraidedCategory C']

variable {h : C ⥤ C'} {g : D ⥤ D'} {f : D ⥤ C} {f' : D' ⥤ C'}
variable {Rf : C ⥤ D} {Rf' : C' ⥤ D'}

/-- Remark 20.42.14 (08I4), explicit-owner form: the pointwise internal-Hom base-change map
attached to a square of left adjoints and chosen closed structures on its horizontal categories.
-/
@[stacks 08I4 "explicit internal-Hom base-change map"]
noncomputable def mapOf
    (H : MonoidalClosed C) (H' : MonoidalClosed C')
    (adj_f : f ⊣ Rf) (adj_f' : f' ⊣ Rf')
    (tensorIso : ∀ A B : C, h.obj (A ⊗ B) ≅ h.obj A ⊗ h.obj B)
    (squareIso : g ⋙ f' ≅ f ⋙ h)
    (K L : C) :
    g.obj (Rf.obj ((ihomOf H K).obj L)) ⟶
      Rf'.obj ((ihomOf H' (h.obj K)).obj (h.obj L)) :=
  derivedBaseChangeMap f f' g h Rf Rf' adj_f adj_f' squareIso
      ((ihomOf H K).obj L) ≫
    Rf'.map (Functor.PullbackInternalHom.comparisonOf H H' h tensorIso K L)

section Typeclass

variable [MonoidalClosed C] [MonoidalClosed C']

/-- Remark 20.42.14 (08I4), generic owner: the internal-Hom base-change map attached to a square
of left adjoints, their right adjunctions, and the tensor comparison for `h`. -/
@[stacks 08I4 "internal-Hom base-change map"]
noncomputable def map
    (adj_f : f ⊣ Rf) (adj_f' : f' ⊣ Rf')
    (tensorIso : ∀ A B : C, h.obj (A ⊗ B) ≅ h.obj A ⊗ h.obj B)
    (squareIso : g ⋙ f' ≅ f ⋙ h)
    (K L : C) :
    g.obj (Rf.obj ((ihom K).obj L)) ⟶
      Rf'.obj ((ihom (h.obj K)).obj (h.obj L)) :=
  mapOf (inferInstance : MonoidalClosed C) (inferInstance : MonoidalClosed C')
    adj_f adj_f' tensorIso squareIso K L

/-- The same base-change map when the horizontal pullback is strong monoidal.  The tensor
comparison is then supplied by the canonical oplax structure and is not a user-level argument. -/
@[stacks 08I4 "strong-monoidal internal-Hom base-change map"]
noncomputable def map_monoidal
    [h.Monoidal]
    (adj_f : f ⊣ Rf) (adj_f' : f' ⊣ Rf')
    (squareIso : g ⋙ f' ≅ f ⋙ h) (K L : C) :
    g.obj (Rf.obj ((ihom K).obj L)) ⟶
      Rf'.obj ((ihom (h.obj K)).obj (h.obj L)) :=
  map adj_f adj_f'
    (fun A B ↦ asIso (Functor.OplaxMonoidal.δ h A B)) squareIso K L

end Typeclass

end CategoryTheory.Adjunction.InternalHomBaseChange
