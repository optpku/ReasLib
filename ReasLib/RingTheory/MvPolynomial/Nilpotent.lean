/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Nilpotent Perturbations of Multivariate Polynomial Endomorphisms

This leaf turns the general module-endomorphism criterion into a polynomial
change-of-variables API.  The generator criterion is the public bridge from
coefficient-ideal calculations to an arbitrary polynomial endomorphism.
-/

@[expose] public section

universe u v

namespace MvPolynomial.AlgHom

variable {R : Type u} [CommRing R]
variable {σ : Type v}

/-- Tag `07RD`: an `R`-algebra endomorphism of `MvPolynomial σ R` is congruent
to the identity modulo `I` when its error takes values in the extended
coefficient ideal `I.map MvPolynomial.C`. -/
@[stacks 07RD "polynomial endomorphism congruent to the identity"]
def IsCongruentToId
    (φ : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) (I : Ideal R) : Prop :=
  ∀ p, φ p - p ∈ Ideal.map MvPolynomial.C I

end MvPolynomial.AlgHom

namespace MvPolynomial

variable {R : Type u} [CommRing R]
variable {σ : Type v}

end MvPolynomial
