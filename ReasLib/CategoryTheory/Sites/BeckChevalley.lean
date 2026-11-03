/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.CategoryTheory.Sites.SheafificationComparison
public import Mathlib.CategoryTheory.Adjunction.Mates
public import ReasLib.CategoryTheory.Sites.Over.Square
import Mathlib.Tactic.CrossRefAttribute

/-!
# Beck-Chevalley comparisons for sites

This leaf packages the sheaf-theoretic Beck-Chevalley comparison associated
to a 2-commutative square of functors of sites.  It is independent of any
particular textbook presentation or geometry of the sites.

The ordinary slice-category square is owned by `Over`, the corresponding
square of localized sheaf pullbacks by `GrothendieckTopology`, and the
general direct-image/inverse-image comparison by `CatCommSq`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace CategoryTheory

namespace Over

variable {C : Type u₁} [Category.{v₁} C]
variable {U' U V' V : C}

section PostMap

variable {D : Type u₂} [Category.{v₂} D]
variable (u : D ⥤ C) {V V' : D} (b : V' ⟶ V)

end PostMap

end Over

namespace CatCommSq

namespace BeckChevalley

variable {C' : Type u₁} [Category.{v₁} C']
variable {C : Type u₂} [Category.{v₂} C]
variable {D' : Type u₃} [Category.{v₃} D']
variable {D : Type u₄} [Category.{v₄} D]

variable (J' : GrothendieckTopology C') (J : GrothendieckTopology C)
variable (K' : GrothendieckTopology D') (K : GrothendieckTopology D)

variable {u' : C' ⥤ D'} {v' : C' ⥤ C} {u : C ⥤ D} {v : D' ⥤ D}

variable [Functor.IsCocontinuous u J K] [Functor.IsCocontinuous u' J' K']
variable [Functor.IsContinuous v K' K] [Functor.IsContinuous v' J' J]
variable [∀ F : C'ᵒᵖ ⥤ Type w, u'.op.HasPointwiseRightKanExtension F]
variable [∀ F : Cᵒᵖ ⥤ Type w, u.op.HasPointwiseRightKanExtension F]
variable [HasWeakSheafify J' (Type w)] [HasWeakSheafify J (Type w)]

end BeckChevalley

end CatCommSq

end CategoryTheory
