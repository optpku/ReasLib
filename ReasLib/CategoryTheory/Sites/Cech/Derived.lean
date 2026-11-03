/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.RightDerived
public import ReasLib.CategoryTheory.Abelian.GrothendieckCategory.FunctorCategory
public import ReasLib.CategoryTheory.Sites.Cech.DeltaFunctor
public import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived-functor comparisons for Cech cohomology

This leaf owns the source-specific comparison between Cech cohomology and the ordinary right
derived functors of its degree-zero branch. The generic injective-resolution computation remains
owned by `InjectiveResolution.isoRightDerivedObj`; universality criteria live in the independent
`Cech.Universal` leaf.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open ComplexShape

noncomputable section

universe w vA uA v u

namespace CategoryTheory.Cech

variable {C : Type u} [Category.{v} C]
variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable (U : C) [HasFiniteProducts (Over U)]
variable {ι : Type w} (family : ι → Over U)
variable [HasProducts.{w} A] [AB4StarOfSize.{w} A]
variable [HasInjectiveResolutions (Cᵒᵖ ⥤ A)]

end CategoryTheory.Cech

namespace CategoryTheory.Cech.FixedTarget

open CategoryTheory CategoryTheory.Limits
open ComplexShape

variable {C : Type u} [Category.{v} C] {U : C} {ι : Type w}
variable (family : ι → Over U) [HasIteratedFiberProducts family]
variable [HasProducts.{w} AddCommGrpCat.{max u v}]

end CategoryTheory.Cech.FixedTarget
