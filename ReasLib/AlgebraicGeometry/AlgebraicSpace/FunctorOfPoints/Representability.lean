/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints.Over

/-!
# Representability by algebraic spaces over a base

A functor on `(Sch/B)ᵒᵖ` is an algebraic space over `B` when it is isomorphic
to `yonedaOver π` for a morphism `π : X ⟶ B` of algebraic spaces. Locally of
finite presentation over `B` is the analogous condition with
`LocallyOfFinitePresentation π`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {B : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace
