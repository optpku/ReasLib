/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.DescentData

/-!
# Pullback of algebraic-space descent data

A commutative square of algebraic spaces over a scheme `S` induces a functor between the
corresponding singleton-family categories of descent data. Different choices of the morphism
across the square give canonically naturally isomorphic functors.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u v

namespace AlgebraicGeometry.AlgebraicSpace.DescentData.Pullback

variable {S : Scheme.{u}} {X X' Y Y' : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace.DescentData.Pullback
