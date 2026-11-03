/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.CommSq
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import ReasLib.CategoryTheory.Adjunction.RelativeCupProduct
import Mathlib.Tactic.CrossRefAttribute

/-!
# Compatibility of relative cup products

This file contains the categorical compatibility statements for the cup-product owner.  The
chapters only specialize these statements to derived categories; no chapter module is imported
here.  The comparison family is explicit because its coherence with the braiding is a genuine
hypothesis, while the cup-product map itself is owned by `Adjunction.relativeDerivedCupProduct`.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe uC vC uD vD

namespace CategoryTheory

variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [BraidedCategory C]
variable {D : Type uD} [Category.{vD} D] [MonoidalCategory D] [BraidedCategory D]
variable {L : C ⥤ D} {R : D ⥤ C}

end CategoryTheory
