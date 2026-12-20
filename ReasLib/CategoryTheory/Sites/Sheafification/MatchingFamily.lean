/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Mathlib.Tactic.CrossRefAttribute

/-!
# Refinement of matching families

This leaf supplies the refinement congruence API for mathlib's concrete
matching families `GrothendieckTopology.Meq`. It is independent of a chosen
sheafification coefficient category beyond concreteness.
-/

@[expose] public section

open CategoryTheory Opposite

universe t w' w v u

namespace CategoryTheory.GrothendieckTopology.Meq

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {D : Type w} [Category.{w'} D]
variable {FD : D → D → Type*} {CD : D → Type t}
variable [∀ X Y, FunLike (FD X Y) (CD X) (CD Y)] [ConcreteCategory.{t} D FD]

/-- Matching families for two covers which refine each other are identified by
transport along the equality of covers induced by antisymmetry. -/
@[stacks 00W8]
def mutualRefinementEquiv
    {X : C} {P : Cᵒᵖ ⥤ D} {𝒰 𝒱 : J.Cover X}
    (hUV : 𝒰 ⟶ 𝒱) (hVU : 𝒱 ⟶ 𝒰) :
    Meq P 𝒰 ≃ Meq P 𝒱 :=
  Equiv.cast (congrArg (Meq P) (le_antisymm (leOfHom hUV) (leOfHom hVU)))

end CategoryTheory.GrothendieckTopology.Meq
