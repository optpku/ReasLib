/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Blowup.NormalizedSequence
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Nagata
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Birational

/-!
# Normalized blowup and birational geometry

This module re-exports the material on normalized blowup sequences for surface
resolution and on the Nagata property for algebraic spaces, defined using a
representable, locally surjective étale atlas from a Nagata scheme. Its birational
geometry imports provide algebraic-space stalks and generic points, together
with results on generic points for birational morphisms of schemes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
