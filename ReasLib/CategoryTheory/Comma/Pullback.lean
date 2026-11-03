/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.Logic.Equiv.Defs

@[expose] public section

noncomputable section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Comma

variable {B : Type u₁} {C : Type u₂} [Category.{v₁} B] [Category.{v₂} C]
variable (G : B ⥤ C) (source target : Comma (𝟭 C) G)

/-- A comma morphism determines its base map and a morphism over the target base. -/
def toSigmaOverMap (φ : source ⟶ target) :
    Σ g : source.right ⟶ target.right,
      (Over.map (G.map g)).obj (Over.mk source.hom) ⟶ Over.mk target.hom :=
  ⟨φ.right, Over.homMk φ.left φ.w⟩

/-- A base map and a morphism over the target base determine a comma morphism. -/
def fromSigmaOverMap
    (σ : Σ g : source.right ⟶ target.right,
      (Over.map (G.map g)).obj (Over.mk source.hom) ⟶ Over.mk target.hom) :
    source ⟶ target where
  left := σ.2.left
  right := σ.1
  w := Over.w σ.2

variable [Limits.HasPullbacks C]

end CategoryTheory.Comma
