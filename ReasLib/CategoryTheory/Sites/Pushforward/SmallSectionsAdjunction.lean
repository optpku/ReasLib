/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Pushforward.SmallSections
public import ReasLib.CategoryTheory.Sites.Topos.Morphism

/-!
# Adjunction for sheaf direct image with small sections

The actual pointwise extension of each sheaf provides both transposition
maps. This interface does not require right extensions of arbitrary
presheaves or a sheafification choice.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe uC vC uD vD w

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]

section Types

variable (G : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
variable [G.IsCocontinuous J K] [G.IsContinuous J K]
variable [∀ F : Sheaf J (Type w), ∀ Y : Dᵒᵖ,
  Small.{w} (StructuredArrow.proj Y G.op ⋙ F.obj).sections]

end Types

end CategoryTheory.Functor
