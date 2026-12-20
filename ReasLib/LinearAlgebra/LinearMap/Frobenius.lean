/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Frobenius-semilinear endomorphisms

For a Frobenius-semilinear endomorphism `F` of a vector space over a field of
prime characteristic, `LinearMap.Frobenius.subId F` is the additive endomorphism
sending `v` to `F v - v`.
-/

@[expose] public section

universe u v

namespace LinearMap.Frobenius

variable {k : Type u} {V : Type v} {p : ℕ}
variable [Field k] [Fact p.Prime] [CharP k p] [AddCommGroup V] [Module k V]

/-- The additive endomorphism `F - 1` associated to a Frobenius-semilinear endomorphism. -/
def subId (F : V →ₛₗ[_root_.frobenius k p] V) : V →+ V :=
  F.toAddMonoidHom - AddMonoidHom.id V

variable [IsAlgClosed k] [FiniteDimensional k V]

end LinearMap.Frobenius
