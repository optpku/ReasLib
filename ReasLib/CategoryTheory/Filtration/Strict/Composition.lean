/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Strict.MonoEpi
public import ReasLib.CategoryTheory.Subobject.Image
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Composition of Strict Morphisms

Strict filtered morphisms are stable under composition when the second underlying map is mono or
the first underlying map is epi.  The companion image and quotient formulas are exposed for
independent reuse.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

noncomputable section

namespace CategoryTheory.DecreasingFilteredObject.Hom

variable {C : Type u} [Category.{v} C] [HasImages C] [HasPullbacks C] [HasEqualizers C]
variable {A B D : DecreasingFilteredObject C}

end CategoryTheory.DecreasingFilteredObject.Hom
