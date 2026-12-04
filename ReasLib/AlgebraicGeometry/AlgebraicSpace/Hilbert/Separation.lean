/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Hilbert.Diagonal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.Separation

/-!
# Separation of the Grothendieck Hilbert functor

This module re-exports the relative diagonal of the Grothendieck Hilbert functor
and the criterion for a functor on schemes over an algebraic space to be
separated. The diagonal module concerns the closed immersion of finite
presentation given by the relative Hilbert diagonal over the base `B`.
Separation over `B` requires the product diagonal to be a closed immersion.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hilbert

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.Hilbert
