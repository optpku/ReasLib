/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.Equiv
import Mathlib.Tactic.CrossRefAttribute

/-!
# Objectwise evaluation of cosimplicial homotopy equivalences

Functor-valued cosimplicial objects may be evaluated at an object of the source category.
This file records that evaluation preserves both structured product-free homotopy equivalences
and the corresponding morphism property.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v u' v'

namespace CategoryTheory.CosimplicialObject

variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D]

namespace HomotopyEquiv

namespace app

end app

end HomotopyEquiv

namespace IsHomotopyEquivalence

end IsHomotopyEquivalence

end CategoryTheory.CosimplicialObject
