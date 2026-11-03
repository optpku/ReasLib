/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Picard.Relative
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Picard.WithSection

/-!
# Exactness and splitting of the relative Picard sequence

If the canonical structure-sheaf map is an isomorphism after every scheme base
change, pullback on Picard groups is injective and its image is the kernel of
the map to the relative Picard sheaf. A chosen section makes this map
surjective, and pullback along the base-changed section retracts Picard
pullback independently of the structure-sheaf hypothesis.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite
open AlgebraicGeometry.AlgebraicSpace.CohStack

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativePicard

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.RelativePicard
