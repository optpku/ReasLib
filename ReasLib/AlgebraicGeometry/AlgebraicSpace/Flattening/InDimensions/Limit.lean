/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Flattening.InDimensions
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Limit.Preservation

/-!
# Limit preservation for the flat-in-dimensions functor on algebraic spaces

This module records preservation of directed inverse limits of affine schemes
by the functor detecting flatness in dimensions at least a fixed natural number
after base change to a scheme over an algebraic space.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Flattening

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} (f : X ⟶ Y) 
variable [LocallyOfFiniteType f]   (n : ℕ)
variable [QuasiCompact f] [LocallyOfFinitePresentation f] 

end AlgebraicGeometry.AlgebraicSpace.Flattening
