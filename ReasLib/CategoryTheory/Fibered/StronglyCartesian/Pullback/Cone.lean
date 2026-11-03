/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.StronglyCartesian.Pullback.Basic

/-!
# Canonical lifted pullback cone

This file packages the chosen strongly-cartesian pullback square as a cone and exposes its
limiting lift, projection, and extensionality API.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.IsStronglyCartesian.Pullback

open IsStronglyCartesian IsHomLift IsPreFibered

variable {C : Type u₁} [Category.{v₁} C]
variable {E : Type u₂} [Category.{v₂} E]
variable (p : E ⥤ C) {x y z : E} (φ : x ⟶ y) (ψ : z ⟶ y)

namespace cone

end cone
end CategoryTheory.Functor.IsStronglyCartesian.Pullback
