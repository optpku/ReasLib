/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Set
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.BaseChange.Injective

/-!
# Finite morphisms and étale base change

This module re-exports finite morphisms of schemes alongside the base-change interfaces
for small étale sheaves. These include the canonical map for set-valued sheaves in a
cartesian square and the abelian sheaf functors and coefficient constructions exported
by `BaseChange.Injective`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Etale.BaseChange

end AlgebraicGeometry.Scheme.Etale.BaseChange

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
