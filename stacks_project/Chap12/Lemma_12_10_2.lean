/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u v

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] [Abelian C]

variable (P : ObjectProperty C)

/- Lemma 12.10.2 [02MP]: the closure-based canonical Serre-class structure is equivalent to
the textbook condition on every exact three-term sequence. Strict fullness is inherent in the
`ObjectProperty.FullSubcategory` model. -/

variable [P.IsSerreClass]

/- The associated full subcategory is abelian. -/

/- Its canonical inclusion into the ambient category is exact. -/

end CategoryTheory.ObjectProperty
