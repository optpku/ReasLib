/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Basic

/-!
# Functoriality of formal coproducts

This module makes the category of formal coproducts functorial in its ambient category.  The
construction retains the indexing type and applies a functor to every component.
-/

@[expose] public section

universe w v u v' u' v'' u''

namespace CategoryTheory
namespace Limits
namespace FormalCoproduct

variable {C : Type u} [Category.{v} C]

/-- The object action underlying componentwise mapping of formal coproducts. -/
def mapObj {D : Type u'} [Category.{v'} D] (F : C ⥤ D)
    (K : FormalCoproduct.{w} C) : FormalCoproduct.{w} D :=
  ⟨K.I, fun i ↦ F.obj (K.obj i)⟩

/-- The morphism action underlying componentwise mapping of formal coproducts. -/
def mapHom {D : Type u'} [Category.{v'} D] (F : C ⥤ D)
    {K L : FormalCoproduct.{w} C} (phi : K ⟶ L) :
    mapObj F K ⟶ mapObj F L :=
  ⟨phi.f, fun i ↦ F.map (phi.φ i)⟩

end FormalCoproduct
end Limits
end CategoryTheory
