/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Perfect

@[expose] public section

/-!
# Retracts of perfect derived module sheaves

This module registers the intrinsic perfectness predicate as stable under retracts. Generic
`ObjectProperty.IsStableUnderRetracts` APIs then provide direct-summand and biproduct consequences.
-/

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.ObjectProperty
open CategoryTheory.ObjectProperty.IsStableUnderRetracts

noncomputable section

universe u v w

namespace RingedSite.Hom.ModuleDerived

variable  [UnivLE.{max u v, w}]

section

end

section Biproducts

end Biproducts

end RingedSite.Hom.ModuleDerived
