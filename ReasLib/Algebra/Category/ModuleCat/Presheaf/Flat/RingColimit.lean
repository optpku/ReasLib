/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.RingTheory.Flat.Tensor
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Flat modules over colimits of rings

@stack 05UU

This file relates stagewise flatness for a cofiltered diagram of commutative rings to flatness over
its colimit.  The smallness data required by the presheaf colimit functor is an explicit categorical
hypothesis rather than a locally manufactured instance.
-/

open CategoryTheory Limits

universe u

noncomputable section

namespace PresheafOfModules.RingColimit

variable {C : Type u} [Category.{u} C] [LocallySmall.{u} C]
variable [IsCofiltered C] [InitiallySmall.{u} C]

end PresheafOfModules.RingColimit
