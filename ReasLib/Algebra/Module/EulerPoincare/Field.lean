/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.GrothendieckGroup.Length
public import ReasLib.Algebra.Module.EulerPoincare

/-!
# Euler-Poincaré functions over fields

Euler-Poincaré functions on finite-dimensional vector spaces over a field are precisely integer
multiples of dimension.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory.ModuleCat

namespace Module.EulerPoincareFunction

variable (k : Type u) [Field k]

end Module.EulerPoincareFunction
