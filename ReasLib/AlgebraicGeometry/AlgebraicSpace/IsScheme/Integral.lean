/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IsScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Finite

/-!
# Points, scheme representability, and integral morphisms of algebraic spaces

This module re-exports the construction of points as field-valued morphisms modulo common
field extensions and the criterion that an algebraic space is a scheme if it is isomorphic
to one represented by a scheme. It also re-exports integral and finite morphisms of algebraic
spaces, defined by testing base change along maps from affine schemes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsScheme

end AlgebraicGeometry.AlgebraicSpace.IsScheme
