/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Basic
public import Mathlib.CategoryTheory.Sites.Equivalence

/-!
# Sheaves on the small Zariski site

The category of open subschemes of a scheme is equivalent to its full small Zariski site.
Transporting the usual open-cover topology across this equivalence identifies sheaves on the
small Zariski site with sheaves on the underlying topological space.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry
open scoped TopCat

noncomputable section

universe u v w

namespace AlgebraicGeometry
namespace Scheme

variable (S : Scheme.{u})

/-- A morphism between open immersions over `S` induces the inclusion between their open
ranges. -/
def smallZariskiRangeMap {U V : S.smallZariskiSite} (f : U ⟶ V) :
    (@Scheme.Hom.opensRange U.left S ((smallZariskiForget S).obj U).hom U.prop) ⟶
      (@Scheme.Hom.opensRange V.left S ((smallZariskiForget S).obj V).hom V.prop) :=
  homOfLE <| by
    change Set.range ((smallZariskiForget S).obj U).hom ⊆
      Set.range ((smallZariskiForget S).obj V).hom
    have h := Over.w ((smallZariskiForget S).map f)
    rw [← h]
    simpa only [Scheme.Hom.comp_base, TopCat.coe_comp, ContinuousMap.coe_comp] using
      Set.range_comp_subset_range (f := ((smallZariskiForget S).map f).left)
        (g := ((smallZariskiForget S).obj V).hom)

end Scheme
end AlgebraicGeometry
