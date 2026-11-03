/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.CommSq
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Pullback.Differentials

/-!
# Composition of differential comparisons for algebraic spaces

The comparison attached to a pasted pair of commutative squares of algebraic spaces is the
composite of the two individual comparisons after the canonical identification of pullback along
a composite with iterated pullback.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom.Differentials

variable {S : Scheme.{u}}
variable {X X' X'' Y Y' Y'' : AlgebraicSpace S}
variable (f : X' ⟶ X) (g : X'' ⟶ X') (u : Y' ⟶ Y) (v : Y'' ⟶ Y')
variable (h : X ⟶ Y) (h' : X' ⟶ Y') (h'' : X'' ⟶ Y'')
variable (sq : CommSq f h' h u) (sq' : CommSq g h'' h' v)

end AlgebraicGeometry.AlgebraicSpace.Hom.Differentials
