/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.K0.VectorBundle.ChernClass
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.Definedness
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.Triangulated

/-!
# Total Chern classes on perfect `K₀`

When a scheme or each of its irreducible components is quasi-compact, derived
total Chern classes descend through triangle relations to a multiplicative map
`K0 X → Completion δ p`.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.K0

variable {S X : Scheme.{u}} (δ : S → ℤ) (p : X ⟶ S)

variable [UniversallyCatenary S] [IsDimensionFunction δ] [LocallyOfFiniteType p]

end AlgebraicGeometry.Scheme.K0
