/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Hilbert.Functor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.FiberComparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeOver.MorphismProperty
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation

/-!
# The Hilbert functor map along a closed immersion

A closed immersion `π : X ⟶ Y` of algebraic spaces over `B` induces a
comparison `X_T ⟶ Y_T` on fibres and a natural transformation
`hilbert (π ≫ y) ⟶ hilbert y`.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hilbert

variable {S : Scheme.{u}} {X Y B : AlgebraicSpace S}

namespace Point

-- The private proof is exported for use in the exposed constructor proof fields.

-- Exposing the carrier and inclusion requires access to the private property proof.

end Point

end AlgebraicGeometry.AlgebraicSpace.Hilbert
