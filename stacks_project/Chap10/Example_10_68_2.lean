/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import ReasLib.RingTheory.Sequence.Regularity
import StacksCheckRecall

/-!
# A regular sequence whose reordering is not regular

@stack 00LG
-/

@[expose] public section

universe u

open MvPolynomial RingTheory.Sequence

variable (k : Type u) [CommRing k] [Nontrivial k]

@[stacks 00LG "canonical regular-sequence predicate"]
#check @RingTheory.Sequence.IsRegular

@[stacks 00LG "inductive regular-sequence criterion"]
#check @RingTheory.Sequence.isRegular_cons_iff
