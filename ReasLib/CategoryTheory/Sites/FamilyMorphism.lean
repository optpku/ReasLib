/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.Hypercover.Zero

/-!
# Morphisms and refinements of indexed arrow families

`PreZeroHypercover.HomOver` describes morphisms between indexed arrow families over a
fixed base arrow `U ⟶ V`. After postcomposing the source family with the base arrow,
such a morphism assigns each source index a target index and a component arrow that
commutes with the structure maps to `V`.

For families over the same object, `PreZeroHypercover.Refines` asserts the existence
of a family morphism.
-/

@[expose] public section

universe w₂ w₁ v u

namespace CategoryTheory.PreZeroHypercover

variable {C : Type u} [Category.{v} C] {U V : C}

/-- A morphism of indexed arrow families over a specified base morphism consists of
reindexing and component morphisms commuting with the arrows to the targets. -/
def HomOver (base : U ⟶ V) (source : PreZeroHypercover.{w₁} U)
    (target : PreZeroHypercover.{w₂} V) : Type (max w₁ w₂ v) :=
  Hom (source.pushforward base) target

/-- An indexed arrow family refines another over the same target when there exists
a reindexing with component morphisms commuting with their structure arrows. -/
def Refines (source : PreZeroHypercover.{w₁} U)
    (target : PreZeroHypercover.{w₂} U) : Prop :=
  Nonempty (Hom source target)

end CategoryTheory.PreZeroHypercover
