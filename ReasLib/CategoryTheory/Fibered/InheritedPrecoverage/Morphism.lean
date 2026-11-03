/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Basic
public import ReasLib.CategoryTheory.Fibered.InheritedPrecoverage.Basic
public import ReasLib.CategoryTheory.Sites.Precoverage.Continuous
public import ReasLib.CategoryTheory.Sites.Precoverage.CoverLifting
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cartesian functors and inherited precoverages

A cartesian functor over a common base carries strongly-cartesian lifts of a precoverage to
strongly-cartesian lifts of the same precoverage.  It also preserves the pullbacks that occur
along those covering arrows.  This is the coverwise owner used before passing to generated
Grothendieck topologies.
-/

@[expose] public section

universe uC vC uS₁ vS₁ uS₂ vS₂

namespace CategoryTheory

namespace Precoverage.StronglyCartesianLift

variable {C : Type uC} [Category.{vC} C]
variable {S₁ : Type uS₁} {S₂ : Type uS₂}
variable [Category.{vS₁} S₁] [Category.{vS₂} S₂]
variable {p₁ : S₁ ⥤ C} {p₂ : S₂ ⥤ C}

end Precoverage.StronglyCartesianLift

end CategoryTheory
