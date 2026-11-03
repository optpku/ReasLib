/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.AlmostCocontinuous.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Exactness of almost cocontinuous pushforward

Almost cocontinuity promotes the continuous pushforward of additive and module
sheaves to an exact functor.
-/

@[expose] public section

open CategoryTheory Limits

universe u₁ u₂ v₁ v₂ w z

namespace CategoryTheory.Functor.IsAlmostCocontinuous

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D]
variable {JC : GrothendieckTopology C} {JD : GrothendieckTopology D}

variable [HasWeakSheafify JC AddCommGrpCat.{w}]
variable [HasSheafify JC AddCommGrpCat.{w}]
variable [JC.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify JD AddCommGrpCat.{w}]
variable [HasSheafify JD AddCommGrpCat.{w}]
variable [JD.WEqualsLocallyBijective AddCommGrpCat.{w}]
variable [HasWeakSheafify JC (Type w)] [HasWeakSheafify JD (Type w)]

end CategoryTheory.Functor.IsAlmostCocontinuous
