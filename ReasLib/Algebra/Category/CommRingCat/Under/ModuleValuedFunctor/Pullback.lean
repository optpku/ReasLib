/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor
public import Mathlib.Algebra.Module.Submodule.EqLocus
public import Mathlib.LinearAlgebra.Prod

/-!
# Pointwise pullback modules

For two morphisms of module-valued functors with a common target,
`pullbackObj` forms the pullback module over an algebra `B`. It is the
submodule of the product of the source modules consisting of pairs
with equal images in the target module.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace ModuleValuedFunctor

variable {A : CommRingCat.{u}} {G H H' : ModuleValuedFunctor.{u, v} A}

/-- The module of pairs whose images under two morphisms of module-valued functors agree. -/
def pullbackObj (g : Hom G H) (α : Hom H' H) (B : Under A) :
    ModuleCat.{v} B.right :=
  ModuleCat.of B.right <| LinearMap.eqLocus
    ((g.app B).hom.comp (LinearMap.fst B.right (G.obj B) (H'.obj B)))
    ((α.app B).hom.comp (LinearMap.snd B.right (G.obj B) (H'.obj B)))

end ModuleValuedFunctor
