/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Localization
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Bifunctor
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Left
import Mathlib.Tactic.CrossRefAttribute

/-!
# Two-variable derived tensor for module sheaves

This file specializes the generic total-left-derived tensor bifunctor to modules over a
commutative ring sheaf.  The site and structure sheaf are the public parameters; the underlying
abelian and monoidal module-category infrastructure remains inferred.
-/

@[expose] public section

open CategoryTheory ComplexShape
-- Local instance justification (defeq pin): the generic ringed-site ModuleCat derived owner is
-- required by the derived-category APIs in this presentation.

-- Local instance justification (defeq pin): tensor also elaborates the commutative-sheaf presentation, using the same canonical derived category.

noncomputable section

universe u v w

namespace RingedSite.Hom.ModuleDerived.Tensor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [UnivLE.{max u v, w}]
variable (O : Sheaf J CommRingCat.{w})

end RingedSite.Hom.ModuleDerived.Tensor
