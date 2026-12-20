/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Prod
public import Mathlib.NumberTheory.Padics.RingHoms
public import ReasLib.Algebra.Module.End.FiniteLength

/-!
# A block endomorphism of two quotients of the p-adic integers

The module forms the product of the quotients of the `p`-adic integers by
the square and cube of their maximal ideal. A block matrix acts by units on
the diagonal, by multiplication by `b` from the cubic quotient to the
square quotient, and by multiplication by `p * c` in the opposite direction.
The factor `p) sends the square of the maximal ideal into its cube, so the
latter map descends to the quotients.
-/

@[expose] public section

noncomputable section

namespace PadicInt

open IsLocalRing

variable (p : ℕ) [Fact p.Prime]

/-- The product of the quotients of the `p`-adic integers by the square and cube of
its maximal ideal. -/
abbrev SquareCubeQuotient :=
  (ℤ_[p] ⧸ maximalIdeal ℤ_[p] ^ 2) × (ℤ_[p] ⧸ maximalIdeal ℤ_[p] ^ 3)

/-- The endomorphism of the square-cube quotient product represented by the block matrix
`((a, b), (p * c, d))`. -/
def squareCubeBlockEnd (a : ℤ_[p]ˣ) (b c : ℤ_[p]) (d : ℤ_[p]ˣ) :
    Module.End ℤ_[p] (SquareCubeQuotient p) :=
  let diagonalA :=
    LinearMap.lsmul ℤ_[p] (ℤ_[p] ⧸ maximalIdeal ℤ_[p] ^ 2) (a : ℤ_[p])
  let upperRight := Submodule.mapQ (maximalIdeal ℤ_[p] ^ 3)
    (maximalIdeal ℤ_[p] ^ 2) (LinearMap.lsmul ℤ_[p] ℤ_[p] b) (by
      rw [maximalIdeal_eq_span_p]
      intro x hx
      change b * x ∈ Ideal.span {(p : ℤ_[p])} ^ 2
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx ⊢
      obtain ⟨y, rfl⟩ := hx
      refine ⟨(p : ℤ_[p]) * b * y, ?_⟩
      ring)
  let lowerLeft := Submodule.mapQ (maximalIdeal ℤ_[p] ^ 2)
    (maximalIdeal ℤ_[p] ^ 3) (LinearMap.lsmul ℤ_[p] ℤ_[p] ((p : ℤ_[p]) * c)) (by
      rw [maximalIdeal_eq_span_p]
      intro x hx
      change ((p : ℤ_[p]) * c) * x ∈ Ideal.span {(p : ℤ_[p])} ^ 3
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hx ⊢
      obtain ⟨y, rfl⟩ := hx
      refine ⟨c * y, ?_⟩
      ring)
  let diagonalD :=
    LinearMap.lsmul ℤ_[p] (ℤ_[p] ⧸ maximalIdeal ℤ_[p] ^ 3) (d : ℤ_[p])
  (diagonalA.coprod upperRight).prod (lowerLeft.coprod diagonalD)

end PadicInt
