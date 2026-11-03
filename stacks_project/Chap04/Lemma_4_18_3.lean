/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Limits.FiniteNonempty.Criteria
import StacksCheckRecall

@[expose] public section

namespace CategoryTheory.Limits

universe v u

variable (C : Type u) [Category.{v} C]

/- Lemma 4.18.3 (1): a category has finite nonempty limits if and only if it has binary products
and equalizers. -/

/- Lemma 4.18.3 (2): a category has finite nonempty limits if and only if it has binary products
and fibre products. -/

/- Lemma 4.18.3: the three finite-nonempty-limit criteria form one equivalence family. -/

end CategoryTheory.Limits
