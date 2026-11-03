/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.McQuillan
public import ReasLib.AlgebraicGeometry.FormalSpectrum.ClosedImmersion
public import ReasLib.AlgebraicGeometry.FormalSpectrum.Representable

/-!
# Closed immersions into McQuillan affine formal algebraic spaces

A closed immersion into a McQuillan affine formal algebraic space has McQuillan
affine source and is induced by a continuous homomorphism with tautness,
closed kernel, and dense image.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.FormalAlgebraicSpace AlgebraicGeometry.AffineFormalAlgebraicSpace

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

end AlgebraicGeometry.FormalAlgebraicSpace
