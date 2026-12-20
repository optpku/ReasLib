/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Transport of Linear Maps Between Module Objects

This leaf owns dependent transport of linear maps across equalities of codomain module objects.
The domain and codomain universes are independent.
-/

@[expose] public section

universe u v w

namespace ModuleCat

variable {R : Type u} [CommRing R]

/-- Transport a linear map across an equality of codomain module objects. -/
def castLinearMap {M : ModuleCat.{w} R} {N N' : ModuleCat.{v} R}
    (h : N = N') (f : M →ₗ[R] N) : M →ₗ[R] N' :=
  match h with
  | rfl => f

end ModuleCat
