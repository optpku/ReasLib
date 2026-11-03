/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Monoidal.Closed.Dualizable
public import ReasLib.CategoryTheory.Monoidal.Closed.LaxMonoidal
import Mathlib.Tactic.CrossRefAttribute

/-!
# Internal Hom comparisons on dualizable objects

The internal-Hom comparison of a strong monoidal functor is invertible when its contravariant
argument is right-dualizable.  This is the generic mechanism behind pullback/internal-Hom
comparison theorems for perfect complexes.
-/

@[expose] public section

open CategoryTheory.MonoidalClosed

noncomputable section

universe u₁ v₁ u₂ v₂

namespace CategoryTheory.Functor.LaxMonoidal.InternalHom

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
variable (F : C ⥤ D) [F.Monoidal]

end CategoryTheory.Functor.LaxMonoidal.InternalHom
