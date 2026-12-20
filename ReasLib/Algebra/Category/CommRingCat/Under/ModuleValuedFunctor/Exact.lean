/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor
public import Mathlib.Algebra.Exact.Basic

/-!
# Pointwise short exactness of module-valued functors

Two composable morphisms are pointwise short exact if, over every algebra,
the first component is injective, its image equals the kernel of the second
component, and the second component is surjective.
-/

@[expose] public section

universe u v

namespace ModuleValuedFunctor.Hom

variable {A : CommRingCat.{u}} {F G H : ModuleValuedFunctor.{u, v} A}

/-- A composable pair of morphisms of module-valued functors is pointwise short exact
when its components are injective, exact, and surjective over every algebra. -/
def IsPointwiseShortExact (f : Hom F G) (g : Hom G H) : Prop :=
  ∀ B, Function.Injective (f.app B) ∧ Function.Exact (f.app B) (g.app B) ∧
    Function.Surjective (g.app B)

end ModuleValuedFunctor.Hom
