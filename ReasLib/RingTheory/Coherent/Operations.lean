/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Coherent.Basic
public import Mathlib.RingTheory.Finiteness.Basic

@[expose] public section

/-!
# Operations on Coherent Modules

@stack 05CW

Closure properties of coherent modules under submodules, linear equivalences, kernels, images,
and cokernels.
-/

universe u v w

open Module.Finite

section

variable {R : Type u} [Ring R]
variable {M : Type v} [AddCommGroup M] [Module R M]
variable {N : Type w} [AddCommGroup N] [Module R N]

end
