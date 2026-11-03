/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import ReasLib.CategoryTheory.Sites.Cech.Additive
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cech cohomology functors

This leaf packages degreewise Cech cohomology as an additive functor. Its hypotheses do not
include exactness of products; that stronger assumption enters only when connecting morphisms are
assembled in `Cech.DeltaFunctor`.
-/

@[expose] public section

open CategoryTheory.Limits

noncomputable section

universe w vA uA v u

namespace CategoryTheory.Cech

variable {C : Type u} [Category.{v} C]
variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable (U : C) [HasFiniteProducts (Over U)]
variable {ι : Type w} (family : ι → Over U)
variable [HasProducts.{w} A]

end CategoryTheory.Cech
