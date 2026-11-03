/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import ReasLib.Algebra.Category.ModuleCat.FinitePresentation
public import ReasLib.Algebra.Homology.CochainComplex.KFlat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Detecting K-flatness on finitely presented modules

@stack 0E8F

For complexes of modules, K-flatness can be detected by tensoring with finitely presented
modules placed in degree zero.  This is the commutative-ring specialization supported by the
symmetric monoidal structure on `ModuleCat`.
-/

@[expose] public section

noncomputable section

open CategoryTheory ComplexShape

universe u

namespace CochainComplex

variable {R : Type u} [CommRing R]

end CochainComplex
