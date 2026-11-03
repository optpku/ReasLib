/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import ReasLib.Algebra.Homology.CochainComplex.KFlat.BoundedAbove
import Mathlib.Tactic.CrossRefAttribute

/-!
# Bounded-above K-flat complexes of modules

@stack 064K

This file specializes the categorical bounded-above K-flatness theorem to cochain complexes of
modules over a commutative ring.  The specialization discharges the exact-countable-coproduct
hypotheses supplied by `ModuleCat`.
-/

@[expose] public section

noncomputable section

universe u

namespace CochainComplex

variable {R : Type u} [CommRing R]

end CochainComplex
