/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.ZeroDimensional

/-!
# Foundations for zero-dimensional pro-étale cohomology

This module re-exports the pro-étale site of a scheme and the constant sheaf
construction. It also exposes the foundations for zero-dimensional étale
cohomology, including residue fields, separably closed fields, and the
cohomology of abelian sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProEt

end AlgebraicGeometry.Scheme.ProEt
