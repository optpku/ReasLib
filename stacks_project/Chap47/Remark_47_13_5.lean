/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.IdealQuotient
import StacksCheckRecall

universe u v

/- Remark 47.13.5: coextension along `A ⟶ A ⧸ I` is naturally isomorphic to
the functor sending an `A`-module to its submodule annihilated by every element of `I`. -/

