/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.FiniteType.ArtinTate
import StacksCheckRecall

@[expose] public section

/-!
@stack 00IS
Lemma 10.51.7 (Artin-Tate), Stacks tag 00IS, is a source-facing formulation of the
canonical intermediate-subalgebra owner.  The reusable declaration is kept in ReasLib;
this chapter file only records the faithful type and the Mathlib primitive used by it.
-/

universe u v

@[stacks 00IS "finitely generated scalar criterion"]
#check @fg_of_fg_of_fg
