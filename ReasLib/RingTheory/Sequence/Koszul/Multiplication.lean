/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ExteriorPower.Multiplication
public import ReasLib.RingTheory.Sequence.Koszul.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Multiplication in Koszul complexes

This leaf records the fixed-degree graded Leibniz rule for contraction by a linear form.  It is
the algebraic owner used by presheaf and sheaf Koszul complexes; no differential graded algebra
packaging or reindexing convention is imposed here.
@stack 0622
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

variable {R E : Type u} [CommRing R] [AddCommGroup E] [Module R E]

