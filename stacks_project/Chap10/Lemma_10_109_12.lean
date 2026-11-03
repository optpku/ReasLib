/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.GlobalDimension.FiniteModule
import StacksCheckRecall

/-!
# Testing Global Dimension on Finite and Cyclic Modules

@stack 065T
-/

@[expose] public section

open CategoryTheory

universe u

variable {R : Type u} [CommRing R]

/- Lemma 10.109.12 (Stacks `065T`): a global-dimension bound is equivalent to the same bound on
all finite modules and to the same bound on all cyclic modules `R ⧸ I`. -/

/- The two atomic characterizations and the constructor from cyclic modules are the reusable
owner API behind the source-facing TFAE. -/

