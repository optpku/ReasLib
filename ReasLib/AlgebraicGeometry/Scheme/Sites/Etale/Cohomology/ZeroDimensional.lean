/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.FieldTheory.IsSepClosed

/-!
# Foundations for zero-dimensional étale cohomology

This module re-exports affine schemes, residue fields of scheme points, and
separably closed fields. It also exposes the small étale site and the Ext-based
cohomology of abelian sheaves for use with these ingredients.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
