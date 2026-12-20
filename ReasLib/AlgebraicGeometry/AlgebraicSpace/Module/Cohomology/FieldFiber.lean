/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Module.End
public import Mathlib.Algebra.Module.MinimalAxioms
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Algebra.Homology.EulerCharacteristic

/-!
# Field-valued bases for étale charts

Let `Y` be an algebraic space over `S` equipped with a map to the algebraic
space represented by `Spec k` over `S`. The definition `FieldFiber.chartToField`
gives a scheme morphism from each small étale chart of `Y` to `Spec k`.
It is obtained by composing the chart map with the given map and interpreting
that composite as a morphism of schemes over `S`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {k : Type u} [Field k] {Y : AlgebraicSpace S}

namespace FieldFiber

/-- The scheme morphism from an étale chart to the specified field spectrum. -/
def chartToField (σ : Spec (.of k) ⟶ S) (π : Y ⟶ ofOver (Over.mk σ))
    (chart : smallEtaleSite Y) : chart.left.left ⟶ Spec (.of k) :=
  (ofOverPreimage (chart.hom ≫ π)).left

end FieldFiber

end AlgebraicGeometry.AlgebraicSpace.Modules
