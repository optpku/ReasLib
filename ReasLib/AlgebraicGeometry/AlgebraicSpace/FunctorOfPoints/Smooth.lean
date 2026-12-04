/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints.Over
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth

/-!
# Smooth morphisms and schemes over algebraic spaces

This module reexports the category of schemes over an algebraic space and the
theory of smooth morphisms of algebraic spaces. Smoothness is defined by testing
the induced maps of schemes in commutative squares with étale vertical maps.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {B : AlgebraicSpace S}

end AlgebraicGeometry.AlgebraicSpace
