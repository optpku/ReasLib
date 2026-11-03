/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.K0.Support.ChernCharacter
public import stacks_project.Chap42.Definition_42_50_3_RationalBivariant

@[expose] public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry.BivariantClass.Nonnegative

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.K0WithSupport

variable {S : Scheme.{u}} [UniversallyCatenary S] (δ : S → ℤ) [IsDimensionFunction δ]
variable {X : Over S} [LocallyOfFiniteType X.hom] {Z : Scheme.{u}}
variable (i : Z ⟶ X.left) [IsClosedImmersion i]

end AlgebraicGeometry.Scheme.K0WithSupport

/- The inferred rationalization retains the supported-perfect character's original type. -/

