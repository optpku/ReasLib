/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.Pushforward.SmallSections
public import ReasLib.CategoryTheory.Sites.Topos.Morphism

/-!
# Ring sheaf direct image from small underlying sheaf sections

The size condition for type-valued sheaves applies to the actual underlying
sheaf of a ring sheaf. Both the adjunction and forget comparison then use
the real per-diagram native pointwise extension maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe uC vC uD vD w

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]

variable (G : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
variable [G.IsCocontinuous J K] [G.IsContinuous J K]
variable [J.HasSheafCompose (forget RingCat.{w})]
variable [K.HasSheafCompose (forget RingCat.{w})]
variable [∀ F : Sheaf J (Type w), ∀ Y : Dᵒᵖ,
  Small.{w} (StructuredArrow.proj Y G.op ⋙ F.obj).sections]

/-- The actual underlying type-valued sheaf supplies size for every ring sheaf diagram. -/
instance ringSheafSectionSmall (F : Sheaf J RingCat.{w}) (Y : Dᵒᵖ) :
    Small.{w} ((StructuredArrow.proj Y G.op ⋙ F.obj) ⋙ forget RingCat.{w}).sections :=
  inferInstanceAs
    (Small.{w} (StructuredArrow.proj Y G.op ⋙
      ((sheafCompose J (forget RingCat.{w})).obj F).obj).sections)

end CategoryTheory.Functor
