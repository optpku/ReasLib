/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.ExteriorPower.Multiplication
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Koszul
public import ReasLib.RingTheory.Sequence.Koszul.Multiplication
import Mathlib.Tactic.CrossRefAttribute

/-!
# Multiplication in Koszul complexes of module presheaves

The objectwise Koszul differential is compatible with the fixed-degree exterior product.  This
is the topology-independent presheaf bridge used by the corresponding sheaf statement.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe u v w

namespace PresheafOfModules.Koszul

variable {C : Type u} [Category.{v} C]
variable (O : Cᵒᵖ ⥤ CommRingCat.{w})

end PresheafOfModules.Koszul
