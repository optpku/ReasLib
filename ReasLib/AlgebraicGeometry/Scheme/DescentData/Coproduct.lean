/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-!
# Descent data and coproduct morphisms

This module compares descent data for a small family of scheme morphisms with descent data for
the morphism from the coproduct of their sources.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Scheme.DescentData

variable {I : Type v} [Small.{u} I] {S : Scheme.{u}}
variable (X : I → Scheme.{u}) (f : ∀ i, X i ⟶ S)

/-- The coproduct family regarded as a family indexed by `PUnit`. -/
abbrev coproductFamily : PUnit.{1} → Scheme.{u} :=
  fun _ ↦ ∐ X

/-- The family indexed by `PUnit` whose sole map is `Sigma.desc f`. -/
abbrev coproductArrow : ∀ p : PUnit.{1}, coproductFamily X p ⟶ S :=
  fun _ ↦ Sigma.desc f

end DescentData
end Scheme
end AlgebraicGeometry
