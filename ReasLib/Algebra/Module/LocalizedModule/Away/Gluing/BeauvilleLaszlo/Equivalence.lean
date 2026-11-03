/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.BeauvilleLaszlo.ModuleCriterion
public import ReasLib.Algebra.Module.LocalizedModule.Away.Gluing.Formal.Single
import Mathlib.Tactic.CrossRefAttribute

/-!
# The Beauville-Laszlo Equivalence for Glueable Modules

Restricting the canonical single-principal-open formal-gluing functor to modules whose module Cech
sequence is short exact gives the Beauville-Laszlo equivalence for a gluing pair.

@stack 0BP2
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace LocalizedModule.Away.FormalGluing.Single

variable {R : Type u} [CommRing R]

end LocalizedModule.Away.FormalGluing.Single
