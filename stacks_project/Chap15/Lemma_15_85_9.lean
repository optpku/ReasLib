/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.TwoTerm.ExtAnnihilation
import StacksCheckRecall

/-!
# Lemma 15.85.9

The source transfer statement is owned by
`CategoryTheory.twoTermExtOneAnnihilatedByIdeal_of_h0_iso_of_hneg1_epi`, using the canonical
Ext-annihilation predicate from the preceding two-term owner.

@stack 0G9J
-/

@[expose] public section

open CategoryTheory

universe u

#check fun {R : Type u} [CommRing R] (K : DerivedCategory (ModuleCat R)) (I : Ideal R) =>
  (CategoryTheory.twoTermExtOneAnnihilatedByIdeal K I : Prop)
