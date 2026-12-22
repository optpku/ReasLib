/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.CategoryTheory.MorphismProperty.Comma

/-!
# Schemes locally of finite type over a base

Relative cycles and the fppf and étale comparison functors use the same category.
The choice of covering sieves belongs to each site.
-/

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

/-- The full subcategory of schemes locally of finite type over `S`. -/
public abbrev RelativeFiniteType (S : Scheme.{u}) :=
  MorphismProperty.Over (@LocallyOfFiniteType) ⊤ S

/-- The structure map is locally of finite type by the defining property. -/
public theorem RelativeFiniteType.locallyOfFiniteType_hom {S : Scheme.{u}} (V : RelativeFiniteType S) :
    LocallyOfFiniteType V.hom :=
  V.prop

end AlgebraicGeometry.Scheme
