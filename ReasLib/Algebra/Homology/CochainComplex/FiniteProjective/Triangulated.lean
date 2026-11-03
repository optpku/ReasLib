/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import ReasLib.Algebra.Homology.CochainComplex.FiniteProjective
import Mathlib.Tactic.CrossRefAttribute

/-!
# Triangulated closure of bounded finite-projective complexes

Shifts and mapping cones preserve bounded finite-projective cochain complexes of modules.  These
facts are the complex-level input for the triangulated closure of perfect derived objects.

@stack 066R
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace CochainComplex.IsBoundedFiniteProjective

variable {R : Type u} [Ring R]

local notation "Cpx" => CochainComplex (ModuleCat R) ℤ

end CochainComplex.IsBoundedFiniteProjective
