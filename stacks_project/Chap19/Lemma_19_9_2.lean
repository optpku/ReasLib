/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Exact.Abelian.SheafYoneda
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u v

noncomputable section

namespace CategoryTheory

variable (A : Type u) [Category.{v} A] [Abelian A]

/- Lemma 19.9.2 (05PN) (1): additive representables are sheaves for the singleton-epimorphism
topology. -/

/- Lemma 19.9.2 (05PN) (2): the resulting sheaf-valued Yoneda functor is fully faithful. -/

/- Lemma 19.9.2 (05PN) (3): the sheaf-valued Yoneda functor is exact. -/

/- Lemma 19.9.2 (05PN) (4): the singleton-epimorphism site has enough points. -/

end CategoryTheory
