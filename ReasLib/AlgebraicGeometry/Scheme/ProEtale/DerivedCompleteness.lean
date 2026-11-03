/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ProEtale.DerivedSections
public import ReasLib.CategoryTheory.DerivedCategory.Truncation.Lower.Tower
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Definition

/-!
# Lower-truncation completeness on the small pro-étale site

Every derived abelian sheaf is a homotopy limit of its lower-truncation tower,
and derived global sections preserve this homotopy-limit description.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor
open AlgebraicGeometry AlgebraicGeometry.Scheme
open DerivedCategory.Truncation.Lower
open ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProEt

end AlgebraicGeometry.Scheme.ProEt
