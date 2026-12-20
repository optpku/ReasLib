/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.FieldTheory.Finite.GaloisField
public import ReasLib.AlgebraicGeometry.Scheme.Characteristic.Prime
public import ReasLib.Algebra.CharP.Frobenius
public import ReasLib.AlgebraicGeometry.Scheme.OverField

/-!
# The rank of a finite field over its prime field

For a finite field `k` of characteristic `p`, `finiteFieldRank k p` is its
dimension over `ZMod p`. This dimension is the exponent of `p` in the
cardinality of `k`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Hom
open scoped AlgebraicGeometry MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]
variable {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]

/-- The exponent `f` such that `#k = p ^ f`. -/
def finiteFieldRank (k : Type u) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime]
    [CharP k p] [Algebra (ZMod p) k] : ℕ :=
  Module.finrank (ZMod p) k

end AlgebraicGeometry.SchemeOverField
