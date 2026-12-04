/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FiniteTypeOver

/-!
# Finite-type schemes over a Noetherian base

This module re-exports `Scheme.FiniteTypeOver S`. It is the full subcategory of
the slice over a Noetherian scheme `S` whose objects have finite-type structure
morphisms. Its morphisms are all scheme morphisms over `S` between those objects.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.FiniteTypeOver

variable {S : Scheme.{u}} [IsNoetherian S]

end AlgebraicGeometry.Scheme.FiniteTypeOver
