/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Abelian.FiniteLength
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {S : ShortComplex C}

/- Lemma 12.9.5: in a short exact sequence the middle object is Noetherian iff the two outer
objects are Noetherian. -/

/- The reusable owner is the Serre-class structure on Noetherian objects. -/

end CategoryTheory
