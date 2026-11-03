/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization.Iterated
public import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Tactic.CrossRefAttribute

/-!
# Splittings under iterated localization

A splitting obtained after two successive restrictions can be transported across the
canonical iterated-slice equivalence to a splitting after one direct restriction.  The
component formulas make this transport usable without unfolding the equivalence.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w z

namespace SheafOfModules.Localization.Iterated

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (R : Sheaf J RingCat.{w})

end SheafOfModules.Localization.Iterated
