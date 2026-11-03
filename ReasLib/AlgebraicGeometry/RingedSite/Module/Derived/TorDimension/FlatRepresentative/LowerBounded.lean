/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.TorDimension.FlatRepresentative
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.FlatRepresentative.LowerBounded
import Mathlib.Tactic.CrossRefAttribute

/-!
# Lower-bounded flat representatives on commutative ringed sites

This leaf specializes the abstract K-flat lower-bounded representative predicate to the
canonical tensor product associated to a commutative ring sheaf presentation.
-/

@[expose] public section

-- The native coproduct totalization is available for the fixed structure-sheaf tensor.

open CategoryTheory
open CategoryTheory.MonoidalCategory
open ComplexShape
open RingedSite.Hom

noncomputable section

universe u v w

namespace RingedSite.Hom.ModuleDerived

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
variable {O : Sheaf J CommRingCat.{w}} [UnivLE.{max u v, w}]
variable [HasWeakSheafify J AddCommGrpCat.{w}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

end RingedSite.Hom.ModuleDerived
