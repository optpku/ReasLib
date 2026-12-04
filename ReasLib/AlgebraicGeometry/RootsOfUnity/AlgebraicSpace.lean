/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.RootsOfUnity.GroupScheme
public import ReasLib.CategoryTheory.Monoidal.PresheafSlice

/-!
# Roots of unity and algebraic spaces

This module re-exports the group-valued functor of points that sends a scheme over the base to
its group of `n`th roots of unity in global sections, with pullback along morphisms. It also
re-exports the functor-of-points description of algebraic spaces, commutative group objects in
Cartesian monoidal categories, and the Cartesian monoidal structure on slices of presheaf categories.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open AlgebraicGeometry.AlgebraicSpace
open scoped AlgebraicGeometry CategoryTheory MonObj MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.RootsOfUnity

namespace Space

end Space

namespace Space

end Space

namespace Space

end Space

end AlgebraicGeometry.RootsOfUnity
