/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.AtWorstNodal
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.EtaleLocal

/-!
# At-worst-nodal morphisms and étale locality

This module re-exports at-worst-nodality, the condition that a syntomic morphism
of relative dimension one has singular subscheme unramified over its base.
It also exports the framework for checking morphism properties in étale
neighborhoods of the source and target, together with categorical tools for
morphism properties and limits.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty

universe u

namespace AlgebraicGeometry.AtWorstNodal

end AlgebraicGeometry.AtWorstNodal
