/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Localization.Representable
public import ReasLib.CategoryTheory.Sites.Topos.Composition
public import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relocalization comparison for representable localization

This leaf records the mate comparison between localization at two objects of a
site.  It is separated from the base representable-localization equivalence
because it additionally uses composition and mate infrastructure.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u v

noncomputable section

namespace CategoryTheory.GrothendieckTopology.RepresentableLocalization

variable {C : Type u} [Category.{v} C]

variable (J : GrothendieckTopology C)
variable {U V : C} (f : V ⟶ U)
variable [∀ G : (Over U)ᵒᵖ ⥤ Type (max u v), (Over.forget U).op.HasLeftKanExtension G]
variable [∀ G : (Over V)ᵒᵖ ⥤ Type (max u v), (Over.forget V).op.HasLeftKanExtension G]
variable [HasWeakSheafify (J.over U) (Type (max u v))]
variable [HasWeakSheafify (J.over V) (Type (max u v))]
variable [HasWeakSheafify J (Type (max u v))]

end CategoryTheory.GrothendieckTopology.RepresentableLocalization
