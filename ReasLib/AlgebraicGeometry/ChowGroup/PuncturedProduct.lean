/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.AlgebraicGeometry.ChowGroup.Localization
public import ReasLib.AlgebraicGeometry.ChowGroup.RationalPoint
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Product.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.OverField.PuncturedOpen
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve

/-!
# Imports for Chow groups of punctured products

This module brings together Chow localization at an open subscheme, classes of rational
points, and the geometry of products of curves with points removed. The punctured opens
are complements of point closures, and their product is realized as an open subscheme of
the full product.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.ChowGroup

end AlgebraicGeometry.ChowGroup
