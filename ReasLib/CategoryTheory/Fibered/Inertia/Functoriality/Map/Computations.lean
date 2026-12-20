/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Map.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Computations for maps of inertia over a base

This leaf exposes the underlying functor, object, automorphism, morphism, and square-comparison
formulas for the relative and absolute based-inertia maps.
-/

@[expose] public section

universe u v u₁ v₁ u₁' v₁' u₂ v₂ u₂' v₂'

namespace CategoryTheory
namespace BasedCategory

open BasedCategory BasedFunctor BasedNatIso BasedNatTrans

variable {C : Type u} [Category.{v} C]
variable
    {S₁ : BasedCategory.{v₁, u₁} C} {S₁' : BasedCategory.{v₁', u₁'} C}
    {S₂ : BasedCategory.{v₂, u₂} C} {S₂' : BasedCategory.{v₂', u₂'} C}

namespace Inertia.map.squareIso

/-- The forward component of the square comparison is the right unitor followed by the
inverse strict projection comparison. -/
@[simp, stacks 04Z4 "absolute-inertia square comparison forward component"]
theorem hom.app (G : S₁ ⥤ᵇ S₂) (x : S₁.obj) :
    (Inertia.map.squareIso G).hom.app x =
      (Functor.rightUnitor S₁.p).hom.app x ≫ G.projectionIso.inv.app x := rfl

/-- The inverse component of the square comparison is the strict projection comparison
followed by the inverse right unitor. -/
@[simp, stacks 04Z4 "absolute-inertia square comparison inverse component"]
theorem inv.app (G : S₁ ⥤ᵇ S₂) (x : S₁.obj) :
    (Inertia.map.squareIso G).inv.app x =
      G.projectionIso.hom.app x ≫ (Functor.rightUnitor S₁.p).inv.app x := rfl

end Inertia.map.squareIso

namespace Inertia.map

end Inertia.map

end BasedCategory
end CategoryTheory
