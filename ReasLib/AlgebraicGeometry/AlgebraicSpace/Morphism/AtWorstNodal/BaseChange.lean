/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.AtWorstNodal.EtaleLocal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.EtaleLocal.BaseChange

/-!
# At-worst-nodal morphisms and base change

This module re-exports at-worst-nodal morphisms of schemes and the framework
for étale-local morphism properties on schemes and algebraic spaces. It brings
these together with the pullback and morphism-property infrastructure used
to formulate stability under base change.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace.AtWorstNodal

end AlgebraicGeometry.AlgebraicSpace.AtWorstNodal
