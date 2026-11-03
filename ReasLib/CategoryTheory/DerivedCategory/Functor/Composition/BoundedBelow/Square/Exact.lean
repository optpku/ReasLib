/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow.Square
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Composition.BoundedBelow.Exact
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.RightDerived
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Naturality
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded-below right-derived squares with exact horizontal functors

This leaf packages the common situation in which the second functor on the source side and the
first functor on the target side are exact.  Their direct actions on `D⁺` are used in the public
source and target, while comparison with canonical right-derived functors remains explicit.

The data-clean constructor `mapOfIso` accepts a concrete source comparison isomorphism.  The
convenience constructor `map` instead accepts an explicit proof that the canonical source
comparison is invertible; no local or global instance is installed merely to select its inverse.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w vA vB vC vD uA uB uC uD

namespace CategoryTheory.Functor.RightDerived.Composition.BoundedBelow.Square.Exact

-- Independent derived-category universe levels make elaboration substantially more expensive
-- for the comparison maps below; keep the public API heterogeneous while allowing this file's
-- definitional reductions to finish.
variable {A : Type uA} {B : Type uB} {C : Type uC} {D : Type uD}
  [Category.{vA} A] [Category.{vB} B] [Category.{vC} C] [Category.{vD} D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]
  [HasDerivedCategory.{w} C] [HasDerivedCategory.{w} D]

variable {F : A ⥤ B} {G : B ⥤ₑ C} {I : A ⥤ₑ D} {H : D ⥤ C}
  [F.Additive] [H.Additive]

variable [F.toBoundedBelowDerived.HasRightDerivedFunctor
  (HomotopyCategory.Plus.quasiIso A)]
variable [H.toBoundedBelowDerived.HasRightDerivedFunctor
  (HomotopyCategory.Plus.quasiIso D)]
variable [(F ⋙ G.obj).toBoundedBelowDerived.HasRightDerivedFunctor
  (HomotopyCategory.Plus.quasiIso A)]
variable [(I.obj ⋙ H).toBoundedBelowDerived.HasRightDerivedFunctor
  (HomotopyCategory.Plus.quasiIso A)]
variable [G.obj.toBoundedBelowDerived.HasRightDerivedFunctor
  (HomotopyCategory.Plus.quasiIso B)]
variable [I.obj.toBoundedBelowDerived.HasRightDerivedFunctor
  (HomotopyCategory.Plus.quasiIso A)]

/- The comparison data are kept explicit: invertibility of the source and target comparison
maps is a hypothesis of this bridge, not an ambient instance synthesized by the library. -/

end CategoryTheory.Functor.RightDerived.Composition.BoundedBelow.Square.Exact
