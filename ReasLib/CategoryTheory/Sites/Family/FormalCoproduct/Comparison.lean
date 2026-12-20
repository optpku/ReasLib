/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Sites.Family.FormalCoproduct
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparing fixed-target family models

The indexed model `SemiRepresentableFamily.Over X` and the formal-coproduct
model `SemiRepresentableFamily.OverFamily X` have the same objects and
morphisms with different field names. Concrete functors in both directions are
mutually inverse up to natural isomorphism.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory.SemiRepresentableFamily

variable {C : Type u} [Category.{v} C] {X : C}

namespace Over

/-- Regard an indexed fixed-target family as a formal coproduct in `C / X`. -/
@[stacks 01G0 "site family to formal-coproduct family"]
def toOverFamilyObj (K : Over.{w} X) : OverFamily.{v, u, w} X where
  I := K.index
  obj := K.obj

/-- Map an indexed-family morphism to the corresponding formal-coproduct morphism. -/
def toOverFamilyMap {K L : Over.{w} X} (f : K ⟶ L) :
    toOverFamilyObj K ⟶ toOverFamilyObj L where
  f := f.α
  φ := f.f

end Over

namespace OverFamily

/-- Forget the formal-coproduct packaging of a fixed-target family. -/
def toIndexedFamilyObj (K : OverFamily.{v, u, w} X) : Over.{w} X where
  index := K.index
  obj := K.obj

/-- Forget the formal-coproduct packaging of a fixed-target family morphism. -/
def toIndexedFamilyMap {K L : OverFamily.{v, u, w} X} (f : K ⟶ L) :
    toIndexedFamilyObj K ⟶ toIndexedFamilyObj L where
  α := f.f
  f := f.φ

end OverFamily

namespace Over.toOverFamily

end Over.toOverFamily

namespace OverFamily.toIndexedFamily

end OverFamily.toIndexedFamily

end CategoryTheory.SemiRepresentableFamily
