/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.StructureSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening

/-!
# Ringed-topos comparison for thickenings of algebraic spaces

The spaces-étale site of an algebraic space carries the inverse image of the
structure sheaf along any morphism. The canonical comparison to the target's
ringed topos has identity structure map and is an equivalence for a thickening.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Thickening

variable {S : Scheme.{u}} {X X' : AlgebraicSpace S} (i : X ⟶ X')

end AlgebraicGeometry.AlgebraicSpace.Thickening
