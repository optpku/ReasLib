/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.InheritedFromHom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Reduced
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Smooth

/-!
# Reduced algebraic spaces and smooth morphisms

This module re-exports the theory of reduced algebraic spaces, defined by the existence
of a representable, étale, locally surjective atlas from a reduced scheme. It also
re-exports smooth morphisms of algebraic spaces, defined by testing smoothness in
commutative squares with étale vertical maps from schemes, and the object-property
framework for inheritance along morphisms.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace CategoryTheory.ObjectProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
