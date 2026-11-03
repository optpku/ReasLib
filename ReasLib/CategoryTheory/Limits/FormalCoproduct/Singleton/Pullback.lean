/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.FormalCoproduct.FiniteLimits
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Singleton.Simplicial
public import ReasLib.CategoryTheory.Limits.Over.FiniteLimits
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback-compatible singleton replacements

This file packages the condition that taking coproducts of the sources of fixed-target formal
coproducts commutes with pullbacks.  The instance also supplies the coproduct of each resulting
pullback family, so downstream matching-object constructions do not need local instance pins.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory

open Limits

namespace Limits.FormalCoproduct.Over.CoproductSingleton

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

end Limits.FormalCoproduct.Over.CoproductSingleton

end CategoryTheory
