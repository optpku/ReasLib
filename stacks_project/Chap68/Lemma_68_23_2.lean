/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Jacobson.FiniteTypePoints

/-!
# Finite-type points lift to closed points over Jacobson algebraic spaces

A finite-type point of a Jacobson algebraic space that lies in the image of a
locally of finite type morphism from a scheme is the image of a closed point of
that scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

open AlgebraicGeometry.AlgebraicSpace

/- Lemma 68.23.2: Let `S` be a scheme. Let `X` be a Jacobson algebraic space over
`S`. For `x ∈ finiteTypePoints X` and `g : ofOver W ⟶ X` locally of finite type
with `W` a scheme, if `x ∈ Set.range (Points.mapOfOver g)`, then there exists a
closed point of `W` mapping to `x`. -/

/- Finite-type points of a Jacobson algebraic space that lie in the image of a
locally of finite type morphism from a scheme are images of closed points of
that scheme. -/

