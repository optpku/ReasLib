/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Based.Construction
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
import Mathlib.Tactic.CrossRefAttribute

/-!
# Construction of maps of inertia over a base

This file owns the `1`-morphism action of relative and absolute inertia for based categories
over a fixed base. It deliberately assumes no fibredness: cartesian properties and
projection-level computations belong to later leaves.
-/

@[expose] public section

universe u v u₁ v₁ u₁' v₁' u₂ v₂ u₂' v₂' u₃ v₃

namespace CategoryTheory
namespace BasedCategory

open BasedCategory BasedFunctor BasedNatIso BasedNatTrans

variable {C : Type u} [Category.{v} C]

section Map

variable
    {S₁ : BasedCategory.{v₁, u₁} C} {S₁' : BasedCategory.{v₁', u₁'} C}
    {S₂ : BasedCategory.{v₂, u₂} C} {S₂' : BasedCategory.{v₂', u₂'} C}

/- Proof strategy: use functor extensionality. On objects the equation is `G.w_obj`; on
morphisms it follows from `G.w` and `RelativeInertia.map.hom`. -/

namespace Inertia.map

/-- The canonical invertible comparison for the square defining the map on absolute inertia.
It is assembled from the functor right unitor and the strict projection comparison of `G`. -/
@[stacks 04Z4 "absolute-inertia map square isomorphism"]
def squareIso (G : S₁ ⥤ᵇ S₂) :
    S₁.p ⋙ 𝟭 C ≅ G.toFunctor ⋙ S₂.p :=
  Functor.rightUnitor S₁.p ≪≫ G.projectionIso.symm

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

end Inertia.map

end Map

end BasedCategory
end CategoryTheory
