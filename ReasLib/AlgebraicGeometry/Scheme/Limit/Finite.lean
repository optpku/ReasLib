/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Limit.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Finite morphisms and scheme limits

This module re-exports the affine scheme limit interface together with the theory
of finite morphisms. For a finite morphism, the inverse image of an affine open
is affine, and its coordinate ring is finite as a module over the coordinate
ring of the open.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Limit

namespace QcqsMorphismBaseChange

end QcqsMorphismBaseChange

end AlgebraicGeometry.Scheme.Limit
