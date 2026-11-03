/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.SingleObj.KernelFiber.Counit
public import ReasLib.CategoryTheory.Fibered.SingleObj.KernelFiber.Unit

/-!
# Equivalence between a standard fiber and a one-object kernel

This module assembles the explicit unit and counit comparisons into the canonical equivalence
between the standard fiber of a one-object functor and the one-object category of its kernel.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor Functor.Fiber
open CategoryTheory.SingleObj

universe u v

namespace MonoidHom

variable {G : Type u} {H : Type v} [Group G] [Group H]

namespace KernelFiber

namespace inverseEquivalence

end inverseEquivalence

namespace equivalence

end equivalence

end KernelFiber

end MonoidHom
