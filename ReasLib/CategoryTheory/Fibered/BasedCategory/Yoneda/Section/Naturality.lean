/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.Yoneda.Section.Construction

/-!
# Naturality of the explicit-cleavage based Yoneda section

This file assembles the objectwise comparisons into natural isomorphisms and exposes both
orientations of their naturality and component computations.
-/

@[expose] public section

universe uC vC uS vS

namespace CategoryTheory

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S]
variable {p : S ⥤ C}

namespace BasedCategory.Yoneda.sectionOfCleavage

namespace unitIso

end unitIso

namespace counitIso

end counitIso

end BasedCategory.Yoneda.sectionOfCleavage

end CategoryTheory
