/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.GerbeMorphism
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic
public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Cartesian
import Mathlib.Tactic.CrossRefAttribute

/-!
# Gerbe morphisms and explicit pseudo-pullbacks

Gerbe morphisms are stable under the explicit pseudo-pullback construction in `Cat/C`.  The
statements live at the heterogeneous `CartesianBasedFunctor` layer, so they apply before choosing
a fixed-universe bicategorical presentation or imposing stack conditions.
-/

@[expose] public section

universe uC vC uX vX uY vY uS vS

namespace CategoryTheory

variable {C : Type uC} [Category.{vC} C]
variable {X : BasedCategory.{vX, uX} C} {Y : BasedCategory.{vY, uY} C}
variable {S : BasedCategory.{vS, uS} C}
variable [X.p.IsFibered] [Y.p.IsFibered]

namespace CartesianBasedFunctor.IsGerbeMorphism

end CartesianBasedFunctor.IsGerbeMorphism

namespace BasedCategory.PseudoPullback.cartesianSnd

end BasedCategory.PseudoPullback.cartesianSnd

end CategoryTheory
