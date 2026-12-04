/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocalizedChern.Classes
public import ReasLib.AlgebraicGeometry.LocalizedChern.Situation.Tensor
public import ReasLib.AlgebraicGeometry.LocalizedChern.RankChoose
public import ReasLib.AlgebraicGeometry.BivariantClass.Additive
public import ReasLib.AlgebraicGeometry.BivariantClass.Intersection
public import ReasLib.AlgebraicGeometry.BivariantClass.Cutoff.Basic
public import ReasLib.AlgebraicGeometry.BivariantClass.FiniteSum
public import ReasLib.AlgebraicGeometry.BivariantClass.Nonnegative.Rational

/-!
# Derived tensor products and localized Chern classes

This module re-exports the setting for derived tensor products of perfect
complexes and the virtual-rank interface for localized Chern classes. For
intersecting closed supports, it gathers bivariant intersection, finite sums,
and degree cutoffs along with the nonnegative-degree rational setting.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators CategoryTheory.DerivedCategory.DerivedTensor

noncomputable section

universe u

namespace AlgebraicGeometry.LocalizedChern

open RingedSpace.ModuleDerived

section

variable {S : Scheme.{u}} [UniversallyCatenary S]
variable {δ : S → ℤ} [IsDimensionFunction δ]
variable {X : Over S} [LocallyOfFiniteType X.hom]
variable {Z₁ Z₂ W : Scheme.{u}}
variable (i₁ : Z₁ ⟶ X.left) (i₂ : Z₂ ⟶ X.left) (iW : W ⟶ X.left)
variable [IsClosedImmersion i₁] [IsClosedImmersion i₂] [IsClosedImmersion iW]
variable (j₁ : Over.mk (iW ≫ X.hom) ⟶ Over.mk (i₁ ≫ X.hom))
variable (j₂ : Over.mk (iW ≫ X.hom) ⟶ Over.mk (i₂ ≫ X.hom))
variable (square : IsPullback j₁.left j₂.left i₁ i₂)
variable (intersection : j₂ ≫ (Over.homMk i₂ rfl : Over.mk (i₂ ≫ X.hom) ⟶ X) =
  (Over.homMk iW rfl : Over.mk (iW ≫ X.hom) ⟶ X))

variable (F₁ F₂ : RingedSpace.ModuleDerived X.left.toRingedSpace)

end

end AlgebraicGeometry.LocalizedChern

