/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Biderivation
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Biderivation formulas for multivariate polynomials

For a target with left and right actions of the polynomial ring,
`MvPolynomial.BiderivationCompatible` expresses that the two Leibniz expansions
of a product of commuting variables agree on the prescribed generator values.
`MvPolynomial.mkBiderivationₗ` applies the word Leibniz formula to a list
representing each monomial and extends the result linearly to polynomials.
-/

@[expose] public section
universe u
open MulOpposite
namespace MvPolynomial

variable (R : Type u) [CommRing R] {σ : Type u} {M : Type u}
variable [AddCommGroup M] [Module R M]
variable [Module (MvPolynomial σ R) M] [Module (MvPolynomial σ R)ᵐᵒᵖ M]

/-- Generator values satisfy the relation needed for a Leibniz map on commuting variables. -/
def BiderivationCompatible (m : σ → M) : Prop :=
  ∀ s t, (X s : MvPolynomial σ R) • m t +
      op (X t : MvPolynomial σ R) • m s =
    (X t : MvPolynomial σ R) • m s + op (X s : MvPolynomial σ R) • m t

/-- Linear extension of the word Leibniz formula, without claiming the Leibniz law
until generator compatibility has been supplied. -/
noncomputable def mkBiderivationₗ (m : σ → M) : MvPolynomial σ R →ₗ[R] M :=
  let rec word : List σ → M
    | [] => 0
    | s :: t =>
        op (List.prod (t.map fun i ↦ (X i : MvPolynomial σ R))) • m s +
          (X s : MvPolynomial σ R) • word t
  Finsupp.lsum R
    (fun xs : σ →₀ ℕ ↦
      (LinearMap.ringLmapEquivSelf R R M).symm (word xs.toMultiset.toList)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

variable [IsScalarTower R (MvPolynomial σ R) M]
variable [IsScalarTower R (MvPolynomial σ R)ᵐᵒᵖ M]
variable [SMulCommClass (MvPolynomial σ R) (MvPolynomial σ R)ᵐᵒᵖ M]

end MvPolynomial
