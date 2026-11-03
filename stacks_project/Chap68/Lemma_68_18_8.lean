/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OverField.DimensionZero
import StacksCheckRecall

/-!
# Conditions on an algebraic space locally of finite type over a field

For an algebraic space locally of finite type over a field, discreteness of the
space of points, vanishing of its topological Krull dimension, vanishing of the
étale-local dimension, and local quasi-finiteness of the structure morphism are
equivalent. If the algebraic space is decent, finiteness of the space of points
implies these conditions.

The source's zero-dimensional conditions are expressed as dimension at most
zero in `WithBot ℕ∞`. For nonempty spaces this means equality with zero, and it
also includes the empty space, whose dimensions are `⊥`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 68.18.8: For an algebraic space locally of finite type over a field,
conditions (2), (3), (4), and (5) are equivalent. -/

/- Lemma 68.18.8: If the algebraic space is decent, condition (1) implies
local quasi-finiteness and hence all four equivalent conditions. -/

end AlgebraicGeometry.AlgebraicSpace
