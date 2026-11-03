/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Underlying.KanFibration
public import ReasLib.AlgebraicTopology.SimplicialObject.Underlying.Surjective
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
@stack 08NZ

# Kan fibrations from simplicial groups

Underlying simplicial sets of simplicial groups are Kan complexes, and epimorphisms of simplicial
groups induce Kan fibrations. Concrete surjectivity statements are exported as companion bridges.
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

universe u

namespace CategoryTheory.SimplicialObject.Grp

namespace underlying

namespace fibration

end fibration

end underlying

end CategoryTheory.SimplicialObject.Grp

namespace CategoryTheory.SimplicialObject.AddGrp

namespace underlying

namespace fibration

end fibration

end underlying

end CategoryTheory.SimplicialObject.AddGrp

namespace CategoryTheory.SimplicialObject.CommGrp

namespace underlying

namespace fibration

end fibration

end underlying

end CategoryTheory.SimplicialObject.CommGrp

namespace CategoryTheory.SimplicialObject.AddCommGrp

namespace underlying

namespace fibration

end fibration

end underlying

end CategoryTheory.SimplicialObject.AddCommGrp
