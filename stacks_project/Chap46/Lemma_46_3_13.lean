/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Linearity
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

namespace ModuleValuedFunctor

variable {A : CommRingCat.{u}} {F G : ModuleValuedFunctor.{u, u} A}

/- Lemma 46.3.13: an additive transformation of module-valued functors that commutes with
units is a morphism of module-valued functors when the target has flat base change. -/

end ModuleValuedFunctor
