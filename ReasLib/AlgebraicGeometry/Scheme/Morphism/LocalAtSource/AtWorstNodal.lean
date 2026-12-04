/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.MorphismProperty.Local
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.AtWorstNodal

/-!
# At-worst-nodal morphisms and étale locality

This module re-exports the étale site, locality for morphism properties, and
the `AtWorstNodal` condition. That condition applies to syntomic morphisms of
relative dimension one and requires their relative singular subscheme to be
unramified over the base.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.AtWorstNodal

end AlgebraicGeometry.AtWorstNodal
