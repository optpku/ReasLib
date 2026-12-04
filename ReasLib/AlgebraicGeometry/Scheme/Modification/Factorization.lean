/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Modification.Elementary

/-!
# Factorization by elementary scheme modifications

This module re-exports finite strings of composable arrows and the setup
for elementary scheme modifications. The latter includes gluing two
rational points over a single point by a finite morphism that is an
isomorphism away from that point, and the setup for squishing a tangent
vector.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

end AlgebraicGeometry

end
