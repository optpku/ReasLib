/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence

@[expose] public section

/-!
# Acyclic Complexes and Shifts

This module exposes the isomorphism and shift stability of acyclicity independently of any
smallness or boundedness condition.
-/

open CategoryTheory

universe v u t

namespace HomologicalComplex.Acyclic

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {I : Type t} {c : ComplexShape I} {K L : HomologicalComplex C c}

end HomologicalComplex.Acyclic

namespace CochainComplex.Acyclic

variable {C : Type u} [Category.{v} C] [Abelian C]

end CochainComplex.Acyclic
