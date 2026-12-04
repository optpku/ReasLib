/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.QuotientSheaf.Pullback

/-!
# Open immersions and quotient sheaves of scheme pre-relations

This module re-exports open immersions of schemes, the underlying maps of scheme morphisms,
flatness, local finite presentation, and the fpqc topology. It also re-exports induced sites
on over categories, morphism properties on comma categories, relative representability, and
the quotient-sheaf imports for pullbacks of scheme pre-relations.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.PreRelation

end AlgebraicGeometry.Scheme.PreRelation
