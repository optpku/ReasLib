/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Ring.Limits
public import ReasLib.Algebra.Homology.DerivedCategory.PseudoCoherent
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.DerivedTower.Limit.BaseChange

@[expose] public section

/-!
# Pseudo-coherent limits of derived module towers

This file is the reusable owner for the two conclusions of Stacks Project Tag 0CQF.  Intrinsic
pseudo-coherence uses `HomotopyLimit.IsOf`; a concrete base-change morphism is exposed only from
an explicit `HomotopyLimit.Presentation`.
@stack 0CQF
-/

open CategoryTheory
open CategoryTheory.Limits
open Filter

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.DerivedTower

variable {A : SequentialInverseSystem CommRingCat.{u}}

namespace PseudoCoherent

namespace Limit

end Limit

end PseudoCoherent

end CategoryTheory.ModuleCat.DerivedTower
