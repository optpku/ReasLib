/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Closure
public import ReasLib.CategoryTheory.ObjectProperty.Localization.Triangulated.VerdierQuotient
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.FlatBaseChange

/-!
# Derived category of quasi-coherent modules on an algebraic stack

For an algebraic stack `X`, `DerivedQCoh X` is the Verdier quotient of
`D_{LQCoh^{fbc}}(𝒪_X)` by the triangulated subcategory of objects with
parasitic cohomology, formed inside `D(𝒪_X) = D(Mod(X_fppf, 𝒪_X))`. This is
not the full subcategory of `D(𝒪_X)` on quasi-coherent cohomology, because
`QCoh(𝒪_X) → Mod(𝒪_X)` is not exact. The analogous étale quotient is
`DerivedQCohEtale`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.ObjectProperty
open AlgebraicGeometry.GroupoidsOver

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

namespace DerivedLQCohFbc

end DerivedLQCohFbc

namespace DerivedQCoh

end DerivedQCoh

end AlgebraicGeometry.AlgebraicStack
