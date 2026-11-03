/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomologicalComplex.DifferentialRescale.Linear
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Scaling the differential of a cochain complex

Multiplying every differential by the same scalar preserves the square-zero relation.  This file
packages that construction independently of the double-complex applications which motivate it.

@stack 0194
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u w

namespace CategoryTheory.CochainComplex

variable {R : Type w} [Semiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C]

namespace rescaleDifferential

end rescaleDifferential

namespace rescaleDifferential

end rescaleDifferential

end CategoryTheory.CochainComplex
