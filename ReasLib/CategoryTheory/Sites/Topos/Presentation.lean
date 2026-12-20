/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Adjunction.LeftExact
public import ReasLib.CategoryTheory.Sites.SheafifiedRepresentable.Hom
public import ReasLib.CategoryTheory.Sites.Topos.Morphism
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Presentations of morphisms of topoi

This module owns the site-level presentation of a morphism of topoi by its
values on sheafified representables.  It is independent of a numbered chapter.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Limits

universe u₁ u₂ v₁ v₂

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

namespace MorphismOfTopoiIn

/-- The sheaf-valued functor induced by a morphism of topoi on sheafified
representables. -/
noncomputable abbrev presentation
    [HasWeakSheafify J (Type (max (max u₁ v₁) (max u₂ v₂)))]
    (f : MorphismOfTopoiIn.{u₁, u₂, v₁, v₂, max (max u₁ v₁) (max u₂ v₂)} J K) :
    C ⥤ Sheaf K (Type (max (max u₁ v₁) (max u₂ v₂))) :=
  GrothendieckTopology.uliftSheafifiedRepresentableFunctor.{max u₂ v₂, v₁, u₁} J ⋙
    f.inverseImageFunctor.obj

namespace Presentation

/-- The Hom-presheaf on `C` associated to a sheaf-valued functor and a target sheaf. -/
abbrev homPresheaf
    (Φ : C ⥤ Sheaf K (Type (max (max u₁ v₁) (max u₂ v₂))))
    (F : Sheaf K (Type (max (max u₁ v₁) (max u₂ v₂)))) :
    Cᵒᵖ ⥤ Type (max (max u₁ v₁) (max u₂ v₂)) :=
  Φ.op ⋙ yoneda.obj F

/-- The object part of the direct image reconstructed from a sheaf-valued
functor presentation. -/
noncomputable abbrev directImageObj
    (Φ : C ⥤ Sheaf K (Type (max (max u₁ v₁) (max u₂ v₂))))
    (hΦ : ∀ F : Sheaf K (Type (max (max u₁ v₁) (max u₂ v₂))),
      Presheaf.IsSheaf J (homPresheaf Φ F))
    (F : Sheaf K (Type (max (max u₁ v₁) (max u₂ v₂)))) :
    Sheaf J (Type (max (max u₁ v₁) (max u₂ v₂))) :=
  ⟨homPresheaf Φ F, hΦ F⟩

/-- The morphism part of the direct image reconstructed from a sheaf-valued
functor presentation. -/
noncomputable abbrev directImageMap
    (Φ : C ⥤ Sheaf K (Type (max (max u₁ v₁) (max u₂ v₂))))
    (hΦ : ∀ F : Sheaf K (Type (max (max u₁ v₁) (max u₂ v₂))),
      Presheaf.IsSheaf J (homPresheaf Φ F))
    {F G : Sheaf K (Type (max (max u₁ v₁) (max u₂ v₂)))} (η : F ⟶ G) :
    directImageObj Φ hΦ F ⟶ directImageObj Φ hΦ G :=
  Sheaf.homEquiv.symm (Functor.whiskerLeft Φ.op (yoneda.map η))

namespace Presents

end Presents

/-- The objectwise Hom-set comparison for the canonical presentation of a
morphism of topoi. -/
noncomputable def homComponent
    [HasWeakSheafify J (Type (max (max u₁ v₁) (max u₂ v₂)))]
    (f : MorphismOfTopoiIn.{u₁, u₂, v₁, v₂, max (max u₁ v₁) (max u₂ v₂)} J K)
    (F : Sheaf K (Type (max (max u₁ v₁) (max u₂ v₂)))) (U : Cᵒᵖ) :
    (f.presentation.op ⋙ yoneda.obj F).obj U ≅ ((f.pushforward).obj F).obj.obj U :=
  Equiv.toIso <|
    (f.adjunction.homEquiv
        (GrothendieckTopology.uliftSheafifiedRepresentable.{max u₂ v₂, v₁, u₁} J U.unop) F).trans
      ((GrothendieckTopology.uliftSheafifiedRepresentableHomEquiv.{max u₂ v₂, u₁, v₁} J
        ((f.pushforward).obj F) U.unop).trans
        (Equiv.refl _))

end Presentation

end MorphismOfTopoiIn

end CategoryTheory
