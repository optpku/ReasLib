/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite-variable models of multivariate polynomials

Finite families of multivariate polynomials descend to a polynomial ring in finitely many
variables. An injective renaming is the corresponding flat extension, and splitting a set of
variables from its complement gives an explicit algebra equivalence.
-/

@[expose] public section

noncomputable section

universe u v w

namespace MvPolynomial

variable {σ : Type u} {τ : Type v} {R : Type w}

/-- The explicit algebra equivalence which first adjoins the variables in `s` and then those in
its complement. -/
@[stacks 01BX "variable splitting"]
noncomputable def splitAlgEquiv [CommSemiring R] (s : Set σ) :
    MvPolynomial (sᶜ : Set σ) (MvPolynomial s R) ≃ₐ[R] MvPolynomial σ R :=
  (sumAlgEquiv R (sᶜ : Set σ) s).symm.trans
    (renameEquiv R ((Equiv.sumComm (sᶜ : Set σ) s).trans
      (@Equiv.Set.sumCompl σ s (Classical.decPred _))))

end MvPolynomial

namespace Ideal.FG

variable {σ : Type u} {R : Type w} [CommSemiring R]

end Ideal.FG
