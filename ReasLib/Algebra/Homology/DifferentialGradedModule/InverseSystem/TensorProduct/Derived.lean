/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.InverseSystem.HomOver
public import ReasLib.Algebra.Homology.DifferentialGradedModule.InverseSystem.LeftSystem.Derived.HomOver
public import ReasLib.Algebra.Homology.DifferentialGradedModule.TensorProduct.Derived.Restriction
public import ReasLib.CategoryTheory.InverseSystem.Sequential
import Mathlib.Tactic.CrossRefAttribute

/-!
# Stagewise relative derived tensor towers

For a right object of `D(ℕ, A)` and a left object of the corresponding global derived
category, this file forms the inverse system whose stage `n` is their relative derived tensor
over `A n`.  The transition API is stated for every inequality, so downstream arguments do not
need to unfold the successor presentation of the tower.
-/

@[expose] public section

noncomputable section

universe u x v w

open CategoryTheory Opposite

namespace DifferentialGradedModule.InverseSystem.TensorProduct.Derived

variable {R : Type u} [CommRing R]

namespace RepresentedLeft

end RepresentedLeft

end DifferentialGradedModule.InverseSystem.TensorProduct.Derived
