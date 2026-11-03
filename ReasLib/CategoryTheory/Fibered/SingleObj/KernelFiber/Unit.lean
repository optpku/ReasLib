/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.SingleObj.KernelFiber.Functors

/-!
# Unit of the standard fiber-kernel equivalence

This module constructs the objectwise unit comparison and packages it as a natural isomorphism.
The computation lemmas expose its underlying vertical morphisms for downstream use.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor Functor.Fiber
open CategoryTheory.SingleObj

universe u v

namespace MonoidHom

variable {G : Type u} {H : Type v} [Group G] [Group H]

namespace KernelFiber

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

end Implementation

namespace unitIsoApp

end unitIsoApp

end KernelFiber

end MonoidHom
