/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Abelian.Yoneda
import StacksCheckRecall

@[expose] public section

open CategoryTheory Opposite

universe v u

variable {A : Type u} [Category.{v} A] [Abelian A]
variable (S : ShortComplex A)

/- Lemma 12.5.8 (1) [05AA]: additive representable functors detect an exact short complex with
epimorphic final map. -/

/- Lemma 12.5.8 (2) [05AA]: additive corepresentable functors detect an exact short complex with
monomorphic initial map. -/

end
