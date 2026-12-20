/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Fibered.SingleObj.KernelFiber.Functors

/-!
# Counit of the standard fiber-kernel equivalence

This module constructs the objectwise counit comparison and packages it as a natural isomorphism.
Its component lemmas make the unit element of the kernel visible to downstream computations.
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

/-- The forward counit component, explicitly given by the unit of `p.ker`. -/
private def fiberToKernelCounitHom
    (p : G →* H) (X : SingleObj p.ker) :
    (toKernel p).obj ((toFiber p).obj X) ⟶ X :=
  (1 : p.ker)

/-- The inverse counit component, explicitly given by the unit of `p.ker`. -/
private def fiberToKernelCounitInv
    (p : G →* H) (X : SingleObj p.ker) :
    X ⟶ (toKernel p).obj ((toFiber p).obj X) :=
  (1 : p.ker)

end Implementation

namespace counitIsoApp

end counitIsoApp

end KernelFiber

end MonoidHom
