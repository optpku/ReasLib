/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Polarized.Groupoids
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Representable.Property
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FinitePresentation
public import ReasLib.CategoryTheory.Fibered.Groupoids.Diagonal.Construction

/-!
# Diagonals in the setting of polarized proper schemes

This module re-exports the groupoid fibrations of polarized proper schemes
and the diagonal into a self-`2`-fiber product. It also brings together
representability for morphisms of groupoid fibrations and the algebraic-space
properties of separation and finite presentation.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory

universe u

namespace AlgebraicGeometry.Polarized

end AlgebraicGeometry.Polarized
