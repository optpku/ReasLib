/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Additive functors on double complexes

Flipping a double complex and taking a coproduct total complex are canonical additive functors.
The instances here let downstream constructions map splittings and homotopies without rebuilding
local additive structures.
-/

@[expose] public section

open CategoryTheory

universe v u w₁ w₂ w₁₂

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]

end HomologicalComplex₂
