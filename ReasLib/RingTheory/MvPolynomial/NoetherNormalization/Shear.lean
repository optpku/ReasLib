/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.MvPolynomial.NoetherNormalization.Triangular

@[expose] public section

/-!
# Invertible triangular coordinate changes

This leaf adds the subtraction inverse and algebra equivalence available over a
commutative ring to the semiring-level additive triangular map.
-/

open MvPolynomial

namespace MvPolynomial.NoetherNormalization

universe u

variable {R : Type u} [CommRing R]
variable {n : ℕ}

/-- The triangular coordinate map that subtracts the prescribed powers used by `addShear`. -/
@[stacks 051N "subtractive triangular polynomial coordinate map"]
noncomputable def subShear (e : Fin n → ℕ) :
    MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin (n + 1)) R :=
  MvPolynomial.aeval
    (Fin.snoc (fun i : Fin n ↦ X i.castSucc - X (Fin.last n) ^ e i) (X (Fin.last n)))

end MvPolynomial.NoetherNormalization
