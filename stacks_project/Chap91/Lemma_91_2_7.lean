/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.RingHom.SquareZero.Fiber
import StacksCheckRecall

@[expose] public section

universe u

/- Lemma 91.2.7
For a square-zero surjection π : A' →+* A, an A-algebra B, a B-module N
with compatible A-action, and c : KernelModule π →ₗ[A] N, solution classes
are canonically bijective to the fibre of restriction on naive cotangent Ext¹
over the coefficient image of the tautological extension class.
-/

