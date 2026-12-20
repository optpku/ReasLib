/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Preadditive.Transfer
public import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pulling back linear structures along fully faithful functors

There are two complementary interfaces. If the source already has a preadditive structure and
the fully faithful functor is additive, only the linear structure is pulled back. If the source
has no chosen preadditive structure, the bootstrap interface pulls back both structures together.
The two cases have distinct names so that downstream code cannot silently switch structures.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory

universe w v₁ v₂ u₁ u₂

variable {R : Type w} [Semiring R]
variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D]
variable [linearD : CategoryTheory.Linear R D]
variable {F : C ⥤ D}

namespace Linear

end Linear

namespace Functor.FullyFaithful

end Functor.FullyFaithful

section ExistingPreadditive

variable [Preadditive C]

namespace Functor.FullyFaithful

/-- The Hom equivalence of a fully faithful additive functor is additive for the existing
preadditive structures. -/
@[stacks 09MJ "additive Hom equivalence of a fully faithful additive functor"]
noncomputable def homAddEquivOfAdditive (hF : F.FullyFaithful) [F.Additive] {X Y : C} :
    (X ⟶ Y) ≃+ (F.obj X ⟶ F.obj Y) where
  toEquiv := hF.homEquiv
  map_add' := fun _ _ ↦ F.map_add

/-- The additive Hom equivalence acts by the functor map. -/
@[simp]
theorem homAddEquivOfAdditive_apply (hF : F.FullyFaithful) [F.Additive]
    {X Y : C} (f : X ⟶ Y) :
    hF.homAddEquivOfAdditive f = F.map f := rfl

end Functor.FullyFaithful

namespace Linear

end Linear

namespace Functor.FullyFaithful

end Functor.FullyFaithful

end ExistingPreadditive

end CategoryTheory

end
