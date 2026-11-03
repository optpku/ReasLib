/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.FiberIsoClassPresheaf.Equivalence.Choice
public import ReasLib.CategoryTheory.Fibered.FiberIsoClassPresheaf.Equivalence.QuasiInverse.ULift

/-!
# Universe-lifted fiber-class presheaves from an equivalence property

This leaf gives the heterogeneous-universe companion of the canonical
choice-based fiber-class presheaf comparison.
-/

@[expose] public section

universe w u v uX vX uY vY

namespace CategoryTheory

open Opposite

variable {C : Type u} [Category.{v} C]

namespace BasedFunctor.IsEquivalence

variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uY} C}

end BasedFunctor.IsEquivalence

end CategoryTheory
