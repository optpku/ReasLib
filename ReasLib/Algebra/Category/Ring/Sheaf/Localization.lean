/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Limits.Filtered
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Sites.LeftExact
public import ReasLib.Algebra.Category.Ring.Presheaf.Localization

/-!
# Localization of sheaves of commutative rings

The localization of a sheaf of commutative rings along a compatible family of submonoids is
modelled by sheafifying the explicit objectwise localization presheaf.  This file exposes the
canonical map and its universal property without repeating the objectwise construction.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.Presheaf.SubmonoidPresheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

section Presheaf

variable {O : Cᵒᵖ ⥤ CommRingCat.{max u v}} (S : SubmonoidPresheaf O)

/-- The sheafification of the objectwise localization presheaf. -/
@[stacks 01D0 "sheafified localization presheaf", stacks 0EMC "localization sheaf"]
protected noncomputable def localizationSheaf : Sheaf J CommRingCat.{max u v} :=
  (presheafToSheaf J CommRingCat).obj S.localizationPresheaf

/-- The morphism between sheafifications induced by the canonical localization map. -/
@[stacks 01D0 "map between sheafifications"]
noncomputable def sheafificationMap :
    (presheafToSheaf J CommRingCat).obj O ⟶ S.localizationSheaf :=
  (presheafToSheaf J CommRingCat).map S.toLocalizationPresheaf

/-- The canonical presheaf morphism from the original presheaf to the underlying
presheaf of its sheafified localization. -/
noncomputable def toSheafifiedLocalization :
    O ⟶ (S.localizationSheaf (J := J)).obj :=
  toSheafify J O ≫ (S.sheafificationMap (J := J)).hom

namespace Sheafification

/-- A morphism from the sheafification of the original presheaf inverts the chosen
sections after composition with the sheafification unit. -/
@[stacks 01D0 "inverting distinguished sections after sheafification"]
def Inverts {A : Sheaf J CommRingCat.{max u v}}
    (f : (presheafToSheaf J CommRingCat).obj O ⟶ A) : Prop :=
  S.MapsToUnits (toSheafify J O ≫ f.hom)

end Sheafification

end Presheaf

section Sheaf

variable {O : Sheaf J CommRingCat.{max u v}} (S : SubmonoidPresheaf O.obj)

/-- The canonical map from a sheaf of rings to its localization sheaf. -/
@[stacks 0EMC "map to localization sheaf"]
noncomputable def toLocalizationSheaf : O ⟶ S.localizationSheaf :=
  (sheafificationIso O).hom ≫
    S.sheafificationMap

/-- A morphism from the original sheaf inverts the chosen local sections. -/
@[stacks 0EMC "inverting distinguished local sections"]
def Inverts {A : Sheaf J CommRingCat.{max u v}} (f : O ⟶ A) : Prop :=
  S.MapsToUnits f.hom

namespace LocalizationSheaf

end LocalizationSheaf

end Sheaf

end CategoryTheory.Presheaf.SubmonoidPresheaf
