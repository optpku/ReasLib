/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import ReasLib.CategoryTheory.Sites.Family.FormalCoproduct
import Mathlib.Tactic.CrossRefAttribute

/-!
# Covering morphisms of formal coproduct families

The covering condition on a morphism of formal coproducts is packaged as a
`MorphismProperty`.  Its fixed-target specialization is the inverse image along the canonical
forgetful functor, so all semantics and multiplicative structure remain owned by the ambient
property.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Limits
open scoped CategoryTheory.SemiRepresentableFamily

variable {C : Type u} [Category.{v} C]

namespace SemiRepresentableFamily

namespace Hom

/-- The family over a target component formed by all source components mapping to it. -/
def fiber {K L : Limits.FormalCoproduct.{w} C} (f : K ⟶ L) (j : L.index) :
    OverFamily.{v, u, w} (L.obj j) where
  I := { i : K.index // f.f i = j }
  obj := fun ⟨i, h⟩ ↦ h ▸ CategoryTheory.Over.mk (f.φ i)

end Hom

/-- Definition 25.3.1 (1): the morphism property on formal coproducts whose fiber over every
target component is a covering family for `J`. -/
@[stacks 01G3 "formal-coproduct covering property"]
def covering (J : GrothendieckTopology C) :
    MorphismProperty (Limits.FormalCoproduct.{w} C) :=
  fun {_ L} f ↦ ∀ j : L.index, (Hom.fiber f j).toSieve ∈ J (L.obj j)

namespace covering

end covering

namespace OverFamily

namespace covering

end covering

end OverFamily

end SemiRepresentableFamily

end CategoryTheory
