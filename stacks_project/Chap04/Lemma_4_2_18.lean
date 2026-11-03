/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.ObjwiseIsoLift
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {A : Type u₁} [Category.{v₁} A]
variable {B : Type u₂} [Category.{v₂} B]
variable (F : A ⥤ B)

/- Lemma 4.2.18 (1): a fully faithful functor with prescribed preimage objects and objectwise
isomorphisms has a unique functorial lift with those objects. -/

/- Lemma 4.2.18 (2): the prescribed lift and the original functor form an explicit equivalence. -/
section

variable [F.Full] [F.Faithful]
variable (jObj : B → A) (i : ∀ X : B, X ≅ F.obj (jObj X))

end

end CategoryTheory.Functor
