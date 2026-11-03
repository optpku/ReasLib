/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.CohomologicalDeltaFunctor.ExactComplex
public import ReasLib.CategoryTheory.Sites.Cech.Cohomology
public import ReasLib.CategoryTheory.Sites.Cech.Exact
public import ReasLib.CategoryTheory.Sites.Cech.FreeAbelian.Comparison
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cech cohomology as a delta functor

When the required products in the Abelian coefficient category are exact, the exact Cech-complex
functor gives a cohomological delta functor by the generic
`CohomologicalDeltaFunctor.ExactComplex` construction. This module only specializes that
construction; the long exact sequence machinery remains in the generic homology layer.
-/

@[expose] public section

open CategoryTheory.Limits
open CategoryTheory.CohomologicalDeltaFunctor

noncomputable section

universe w vA uA v u

namespace CategoryTheory.Cech

variable {C : Type u} [Category.{v} C]
variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable (U : C) [HasFiniteProducts (Over U)]
variable {ι : Type w} (family : ι → Over U)
variable [HasProducts.{w} A] [AB4StarOfSize.{w} A]

end CategoryTheory.Cech

namespace CategoryTheory.Cech.FixedTarget

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.CohomologicalDeltaFunctor

variable {C : Type u} [Category.{v} C] {U : C} {ι : Type w}
variable (family : ι → Over U)
variable [HasIteratedFiberProducts family]
variable [HasProducts.{w} AddCommGrpCat.{max u v}]

end CategoryTheory.Cech.FixedTarget
