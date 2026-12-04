/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Representable
import Mathlib.Tactic.CrossRefAttribute

/-!
# Sites and representability by algebraic spaces

This module re-exports the big Zariski and fpqc topologies on schemes, together with tools for
sheaves, over sites, locally surjective maps, products, and subfunctors. It also re-exports the
representability criterion for maps of presheaves on schemes over a base: every pullback along
a map from a scheme's representable presheaf must be an algebraic space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry

end AlgebraicGeometry
