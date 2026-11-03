/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.EulerPoincare
public import ReasLib.Algebra.Category.ModuleCat.GrothendieckGroup.Rank.PID
import Mathlib.Tactic.CrossRefAttribute

/-!
# Euler-Poincaré functions over the integers

Euler-Poincaré functions on finitely generated integer modules are classified by
their value on the rank-one free module.
-/

@[expose] public section

noncomputable section

open CategoryTheory.ModuleCat

namespace Module.EulerPoincareFunction

end EulerPoincareFunction

end Module
