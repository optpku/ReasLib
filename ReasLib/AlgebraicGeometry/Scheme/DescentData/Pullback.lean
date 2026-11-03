/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DescentData

/-!
# Pullback of scheme descent data

A commutative square of scheme morphisms induces a functor between the corresponding
singleton-family categories of descent data. Different choices of the morphism across the
square give canonically naturally isomorphic functors.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.DescentData.Pullback

variable {X X' S S' : Scheme.{u}}

end AlgebraicGeometry.Scheme.DescentData.Pullback
