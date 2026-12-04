/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Constructible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Tensor products and constructibility on the small étale site

This module re-exports constructibility of étale module sheaves, the tensor
product induced by monoidal sheafification, and the fixed-factor derived
tensor functors obtained from cochain tensor totalization. It also makes
the derived category's standard t-structure available.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.DerivedCategory
  CategoryTheory.MonoidalCategory CategoryTheory.Sheaf
open scoped CategoryTheory.DerivedCategory.DerivedTensor

universe u v

namespace AlgebraicGeometry.Scheme

-- Local declaration justification (instance diamond): `Sheaf` is a `FullSubcategory`,
-- so `HasZeroMorphisms`/`Preadditive` are synthesized from that embedding, while
-- `DerivedCategory.Q` is typed using `Abelian.toPreadditive` zeros.

end AlgebraicGeometry.Scheme
