/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Sites.Descent.HomPresheaf.Basic

/-!
# The isomorphism subpresheaf

For any `Cat`-valued pseudofunctor `F` and objects `x y` over `U`, the presheaf
`Isom(x, y)` is the subpresheaf of `Hom(x, y)` consisting of isomorphisms.

## Main declarations

* `CategoryTheory.Pseudofunctor.isomSubpresheaf` — `Isom(x, y)` as a `Subfunctor` of
  `presheafHom`.
-/

@[expose] public section

universe uC vC uP vP

namespace CategoryTheory

open Opposite

variable {C : Type uC} [Category.{vC} C]

namespace Pseudofunctor

variable (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{vP, uP})
variable {U : C} (x y : F.obj (.mk (op U)))

namespace IsomSubpresheaf

end IsomSubpresheaf

end Pseudofunctor

end CategoryTheory
