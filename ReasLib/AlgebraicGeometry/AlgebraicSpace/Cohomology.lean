/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicGeometry.Spec
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.GroupTheory.Torsion

/-!
# Prerequisites for cohomology of algebraic spaces

This module re-exports the étale and fpqc topologies on schemes and the
Ext-based cohomology of abelian sheaves on a site. It also brings together
smooth morphisms, affine spectra, representable morphism properties, local
surjectivity on sites, and torsion in groups.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

noncomputable section

end

end AlgebraicGeometry
