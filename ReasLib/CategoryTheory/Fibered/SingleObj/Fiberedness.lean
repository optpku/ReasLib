/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Fibered.Criteria
public import ReasLib.CategoryTheory.Fibered.InGroupoids
public import ReasLib.CategoryTheory.Fibered.SingleObj.KernelFiber.Equivalence

/-!
# Fibredness criteria for one-object functors

This module characterizes fibredness, and fibredness in groupoids, of the one-object functor
induced by a group homomorphism in terms of surjectivity.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor

universe u v

namespace MonoidHom

variable {G : Type u} {H : Type v} [Group G] [Group H]

namespace toFunctor

end toFunctor

end MonoidHom
