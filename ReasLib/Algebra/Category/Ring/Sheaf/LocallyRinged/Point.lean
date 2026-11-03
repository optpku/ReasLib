/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import Mathlib.RingTheory.LocalRing.Basic
public import ReasLib.Algebra.Category.Ring.Sheaf.LocallyRinged
public import ReasLib.Algebra.Category.Ring.Sheaf.Point
import Mathlib.Tactic.CrossRefAttribute

/-!
# Point criteria for locally ringed sheaves

These statements separate the two ingredients of a locally ringed sheaf.  Local unit dichotomy
is detected by the zero-or-local alternative on stalks, while local nontriviality is detected by
nontriviality of the stalk rings.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u v

namespace CategoryTheory.Sheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable (𝒪 : Sheaf J CommRingCat.{max u v})

section UnitDichotomy

end UnitDichotomy

section Nontriviality

variable [HasWeakSheafify J (Type (max u v))]
variable [J.HasSheafCompose (forget CommRingCat.{max u v})]

end Nontriviality

end CategoryTheory.Sheaf
