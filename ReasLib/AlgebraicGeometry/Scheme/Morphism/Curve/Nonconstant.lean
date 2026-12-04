/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Nonconstant
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Dominant.Integral
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve

/-!
# Nonconstant morphisms and curves

This module re-exports nonconstancy of scheme morphisms, expressed by the existence
of two points with distinct images, and the definition of a curve as a variety of
dimension one over a field. It also exports the criteria for dominance between
integral schemes in terms of generic points, affine sections, and stalks.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

end AlgebraicGeometry.Scheme.Hom
