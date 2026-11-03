/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Idempotents.Preadditive.Splitting
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {X : C}

/- Lemma (0H9P) (1): the factorization of the complement through the kernel
is a retraction and a cokernel of f. -/

/- Lemma (0H9P) (2): the factorization of the complement through the cokernel
is a section and a kernel of f. -/

/- Lemma (0H9P) (3): factoring f through the kernel of 𝟙 X - f gives a
retraction which is also a cokernel of 𝟙 X - f. -/

/- Lemma (0H9P) (4): factoring f through the cokernel of 𝟙 X - f gives a
section which is also a kernel of 𝟙 X - f. -/

