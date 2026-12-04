/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.MorphismProperty.Local
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.AtWorstNodal

/-!
# At-worst-nodal morphisms and locality on the target

This module re-exports `AtWorstNodal`, the condition that a morphism is
syntomic of relative dimension one and its relative singular subscheme is
unramified over the base. It brings this definition together with the fpqc
topology on schemes and the categorical framework for local morphism
properties.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.AtWorstNodal

end AlgebraicGeometry.AtWorstNodal
