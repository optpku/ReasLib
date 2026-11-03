/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.InGroupoids.Pullback
public import ReasLib.CategoryTheory.Fibered.StronglyCartesian.Pullback.Cone
import StacksCheckRecall

@[expose] public section

open CategoryTheory.Limits

namespace CategoryTheory.Functor.IsFibered.InGroupoids.Pullback

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C]
variable {E : Type u₂} [Category.{v₂} E]
variable (p : E ⥤ C) [Functor.IsFibered.InGroupoids p]
variable {x y z : E} (phi : x ⟶ y) (psi : z ⟶ y)
variable [HasPullback (p.map phi) (p.map psi)]

/- Lemma 4.35.15 (1): pullbacks in the base lift to pullbacks in a category fibred in
groupoids. -/

/- Lemma 4.35.15 (2): the image of the lifted pullback apex is the chosen pullback apex in the
base category. -/

/- Lemma 4.35.15 (3): the projection of a groupoid-fibred category preserves the lifted
pullback in the base. -/

end CategoryTheory.Functor.IsFibered.InGroupoids.Pullback
