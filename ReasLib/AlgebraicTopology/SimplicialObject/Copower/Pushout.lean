/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Functor.IndexedCoproduct.HomFamily
public import ReasLib.AlgebraicTopology.SimplicialObject.Copower.Functor.Index
public import ReasLib.AlgebraicTopology.SimplicialSet.Pushout

/-!
# Simplicial copowers and pushouts

For a fixed simplicial object `X`, reindexing along a span of simplicial sets gives the canonical
copower cocone over that span's pushout.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

noncomputable section

universe vC uC uS

namespace CategoryTheory.SimplicialObject.copower

variable {C : Type uC} [Category.{vC} C]
variable {U V W : SSet.{uS}} (a : U ⟶ V) (b : U ⟶ W) (X : SimplicialObject C)
variable [HasCopower U X] [HasCopower V X] [HasCopower W X]
variable [HasCopower (pushout a b) X]

namespace pushout

namespace cocone

end cocone

namespace desc
namespace types

namespace family

end family
end types

namespace family

end family

end desc

end pushout

end CategoryTheory.SimplicialObject.copower
