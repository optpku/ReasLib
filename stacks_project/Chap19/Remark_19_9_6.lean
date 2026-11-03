/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Exact.SheafYoneda
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits

universe u v

noncomputable section

variable {A : Type u} [Category.{v} A] [Preadditive A] [HasFiniteProducts A]
  (E : ExactStructure A)

/- Remark 19.9.6 (1): an exact structure specifies admissible kernel-cokernel pairs and their
closure under isomorphisms, compositions, pushouts, and pullbacks. -/
@[stacks 05SF "exact structure"] #check
  (E : ExactStructure A)

/- Remark 19.9.6 (2): singleton admissible epimorphisms generate a Grothendieck topology. -/

/- Remark 19.9.6 (3): the additive Yoneda functor lifts to sheaves on that topology. -/

/- Remark 19.9.6 (4): the sheaf-valued Yoneda embedding is fully faithful. -/

/- Remark 19.9.6 (5): admissible pairs are exactly the pairs mapped to short exact sequences. -/

/- Remark 19.9.6 (6): the essential image is closed under extensions. -/

