/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.K0.Ring
public import ReasLib.AlgebraicGeometry.Scheme.K0.VectorBundle.ChernCharacter
public import ReasLib.CategoryTheory.Pretriangulated.K0.Universal
public import ReasLib.AlgebraicGeometry.Scheme.K0.DerivedChernClass
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.Tensor

/-!
# The Chern character on perfect `K₀`

When a scheme or each of its irreducible components is quasi-compact, derived
Chern characters lift additively through triangle relations and multiplicatively
through derived tensor product to a ring homomorphism
`K0 X →+* RationalCompletion δ p`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Pretriangulated TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.K0

variable {S X : Scheme.{u}} (δ : S → ℤ) (p : X ⟶ S)
variable [UniversallyCatenary S] [IsDimensionFunction δ] [LocallyOfFiniteType p]

end AlgebraicGeometry.Scheme.K0
