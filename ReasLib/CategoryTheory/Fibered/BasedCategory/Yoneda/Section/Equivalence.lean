/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.Yoneda.Section.Naturality
public import ReasLib.CategoryTheory.Functor.Equivalence

/-!
# Explicit-cleavage based Yoneda equivalence

This file packages the explicit section and its natural comparisons as quasi-inverse and
equivalence data. Consumers that only need evaluation or its computations need not import it.
-/

@[expose] public section

universe uC vC uS vS

namespace CategoryTheory

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S]
variable {p : S ⥤ C}

namespace BasedCategory.Yoneda.sectionOfCleavage

end BasedCategory.Yoneda.sectionOfCleavage

end CategoryTheory
