/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.Adequacy.Kernel
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.BaseChange
public import ReasLib.Algebra.Category.CommRingCat.Under.ModuleValuedFunctor.BaseChangeMaps

/-!
# Kernel presentations and change of base ring

This module re-exports the adequacy predicates for kernel presentations and the
change-of-rings infrastructure. An adequate presentation describes a functor as
the kernel of a map obtained from a module homomorphism by a specified functor.
The base change imports provide extension and restriction of scalars for modules
and the description of commutative algebras as objects under their base ring.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

variable {A A' : CommRingCat.{u}}

namespace ModuleValuedFunctor

namespace Adequate

end Adequate

end ModuleValuedFunctor
