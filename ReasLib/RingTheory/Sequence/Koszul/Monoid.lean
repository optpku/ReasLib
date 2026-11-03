/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.ChainComplex.Monoidal.Symmetric
public import ReasLib.Algebra.Homology.HomologicalComplex.Monoidal.Component
public import ReasLib.CategoryTheory.GradedObject.Monoid
public import ReasLib.RingTheory.Sequence.Koszul.Multiplication
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
import Mathlib.Tactic.CrossRefAttribute

/-!
# Koszul complexes as commutative monoid objects

@stack 062K

The exterior unit and wedge product assemble into chain maps for the Koszul differential. This
packages the ordinary module-valued Koszul complex as a commutative monoid in nonnegative chain
complexes, with commutativity measured by the Koszul braiding.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape
open CategoryTheory.MonObj

noncomputable section

universe u

namespace KoszulComplex

variable {R E : Type u} [CommRing R] [AddCommGroup E] [Module R E]

end KoszulComplex
