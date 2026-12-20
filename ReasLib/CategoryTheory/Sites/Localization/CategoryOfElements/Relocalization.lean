/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Sites.Localization.CategoryOfElements
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relocalization between categories of elements

A morphism `s : G ⟶ F` of set-valued sheaves induces a functor from the
opposite category of elements of `G` to that of `F`.  This module owns that
functor, its strict compatibility with the two localization projections, and
the resulting morphism of topoi.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.Sheaf.Localization

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {G F : Sheaf J (Type v)} (s : G ⟶ F)

/-- Lemma 18.21.4 (04J4): the functor between category-of-elements
localization sites induced by `s : G ⟶ F`. -/
@[stacks 04J4 "site functor"]
abbrev relocalizationFunctor : G.obj.Elementsᵒᵖ ⥤ F.obj.Elementsᵒᵖ :=
  (NatTrans.mapElements s.hom).op

/-- The canonical isomorphism expressing compatibility of relocalization
with the two category-of-elements projections. -/
@[stacks 04J4 "projection comparison"]
noncomputable def relocalizationProjectionIso :
    relocalizationFunctor s ⋙ localizationProjection F ≅
      localizationProjection G :=
  Iso.refl _

end CategoryTheory.Sheaf.Localization
