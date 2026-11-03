/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.PNat.Basic
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.PowerSeries.Log

@[expose] public section

noncomputable section

namespace AlgebraicGeometry.ChernPolynomial.Newton

/-- The integral Newton polynomial in variables indexed by positive degree, obtained by
expressing a power sum in the elementary symmetric polynomials. -/
noncomputable def polynomial (p : ℕ+) : MvPolynomial ℕ ℤ :=
  MvPolynomial.rename (fun i : Fin (p : ℕ) ↦ (i : ℕ))
    ((MvPolynomial.esymmAlgEquiv (Fin (p : ℕ)) ℤ (Fintype.card_fin _)).symm
      ⟨MvPolynomial.psum (Fin (p : ℕ)) ℤ p,
        MvPolynomial.psum_isSymmetric (Fin (p : ℕ)) ℤ p⟩)

/-- The elementary-symmetric specialization in `n` root variables, with index `i`
standing for the Chern variable `cᵢ₊₁`. -/
def elementaryValue (n : ℕ) (i : ℕ) : MvPolynomial (Fin n) ℤ :=
  MvPolynomial.esymm (Fin n) ℤ (i + 1)

/-- The augmented Newton family in variables `r, c₁, c₂, …`; degree zero is the rank
variable and positive degrees are obtained by shifting the variables of `polynomial`. -/
noncomputable def augmented : ℕ → MvPolynomial ℕ ℤ
  | 0 => MvPolynomial.X 0
  | n + 1 => MvPolynomial.rename Nat.succ (polynomial n.succPNat)

/-- The formal Chern series `1 + c₁T + c₂T² + ⋯` over rational Chern polynomials. -/
def chernSeries : PowerSeries (MvPolynomial ℕ ℚ) :=
  PowerSeries.mk fun
    | 0 => 1
    | n + 1 => MvPolynomial.X n

end AlgebraicGeometry.ChernPolynomial.Newton
