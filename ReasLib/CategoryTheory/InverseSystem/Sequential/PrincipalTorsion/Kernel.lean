/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import ReasLib.CategoryTheory.InverseSystem.Sequential.PrincipalTorsion.Power
import Mathlib.Tactic.CrossRefAttribute

/-!
# Kernel presentations of principal torsion systems

A kernel presentation identifies the tail of a sequential inverse system with the positive
power-kernel system of an object on which the chosen scalar acts epimorphically.  It is the
categorical owner of the divisible-kernel condition, independent of sheaves or global sections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v w

namespace CategoryTheory.SequentialInverseSystem.PrincipalTorsion

variable {R : Type w} [CommSemiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [HasKernels C]

section Abelian

variable {R : Type w} [CommRing R]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]

end Abelian

end CategoryTheory.SequentialInverseSystem.PrincipalTorsion
