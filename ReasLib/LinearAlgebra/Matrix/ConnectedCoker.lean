/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import ReasLib.LinearAlgebra.BilinearForm.IntegralLattice
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import ReasLib.LinearAlgebra.Matrix.MulVecOrder

/-!
# Torsion subgroups as modules over residue rings

For an additive commutative group and a natural number `n`, the subgroup
of elements killed by `n` has a canonical module structure over `ZMod n`.
Integer scalar multiplication descends to residue classes because multiples
of `n` act by zero on the subgroup.
-/

@[expose] public section

open scoped BigOperators

universe u

namespace AddSubgroup.torsionBy

/-- The canonical `ZMod n`-module structure on the subgroup killed by `n`. -/
instance instModuleZMod {G : Type u} [AddCommGroup G] {n : ℕ} :
    Module (ZMod n) (AddSubgroup.torsionBy G (n : ℤ)) :=
  AddSubgroup.torsionBy.zmodModule

end AddSubgroup.torsionBy

namespace Matrix

end Matrix
