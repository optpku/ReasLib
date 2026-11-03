/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Category.TopCat.DiagramOpens.SimplicialMap

/-!
# Inverse image on the Zariski site of a simplicial space

A morphism of simplicial spaces induces a functor of Zariski sites by
degreewise inverse image of opens.
-/

@[expose]
public section

universe u

open CategoryTheory TopologicalSpace TopCat

namespace CategoryTheory.SimplicialObject

/- The functor `u : zariskiSite X ⥤ zariskiSite Y` sending an open of a stage of `X`
to its inverse image under the corresponding component of `f : Y ⟶ X`. -/

/- `zariskiMap f` sends `DiagramOpens.ofOpens X c U` to the inverse image of `U` along
`f.app c`. -/

/- `zariskiMap f` preserves the underlying stage morphism of a morphism of diagram opens. -/

end CategoryTheory.SimplicialObject
