/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.GenericallyFinite
import StacksCheckRecall

/-!
# Generically finite morphisms of algebraic spaces

For a quasi-separated finite-type morphism of algebraic spaces, finiteness of a
field-valued fibre over a codimension-zero point is equivalent to pointwise
quasi-finiteness over that point and to finiteness of the morphism after
shrinking the target to an open subspace. If the target is decent, these are
also equivalent to finiteness of the set-theoretic fibre.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 68.21.1: Finiteness of a field-valued fibre over a codimension-zero
point, pointwise quasi-finiteness over that point, and finiteness over an open
target neighbourhood are equivalent. -/

/- Lemma 68.21.1: If the target is decent, these conditions are also
equivalent to finiteness of the set-theoretic fibre. -/

