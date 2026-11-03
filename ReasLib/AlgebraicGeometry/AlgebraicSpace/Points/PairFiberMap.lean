/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.PairFiber

/-!
# Induced maps on point-fibres of algebraic spaces

A morphism `Z' ⟶ Z` over a cartesian square induces a map of point-fibres
`F_{x, z'} → F_{x, z}` by restriction of the map on points of the apex.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Points

variable {S : Scheme.{u}}

section

variable {W W' X Z Z' : AlgebraicSpace S}
variable {p : W ⟶ X} {q : W ⟶ Z} {p' : W' ⟶ X} {q' : W' ⟶ Z'}
variable (φ : W' ⟶ W) (hZ : Z' ⟶ Z)

end

section

variable {W X Z Z' : AlgebraicSpace S}
variable (p : W ⟶ X) (q : W ⟶ Z) (hZ : Z' ⟶ Z)

end

end AlgebraicGeometry.AlgebraicSpace.Points
