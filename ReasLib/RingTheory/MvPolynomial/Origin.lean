/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Ideals at the origin of a multivariate polynomial ring

Evaluation at the zero tuple is the constant-coefficient map to the base ring.
`MvPolynomial.spanMapCX σ m` contracts an ideal `m` along this map. Its elements
are exactly the polynomials whose constant coefficient belongs to `m`. The map
is surjective because every coefficient is the image of a constant polynomial,
so the contraction of a maximal ideal is maximal.
-/

@[expose] public section

universe u v

namespace MvPolynomial

variable {R : Type u} [CommRing R]

/-- The contraction of an ideal `m` of `R` along `constantCoeff`. -/
noncomputable def spanMapCX (σ : Type v) (m : Ideal R) : Ideal (MvPolynomial σ R) :=
  m.comap (constantCoeff : MvPolynomial σ R →+* R)

/-- A multivariate polynomial belongs to `spanMapCX σ m` exactly when its constant coefficient
belongs to `m`. -/
theorem mem_spanMapCX {σ : Type v} {m : Ideal R} {p : MvPolynomial σ R} :
    p ∈ spanMapCX σ m ↔ constantCoeff p ∈ m :=
  Iff.rfl

/-- The origin ideal is maximal whenever the coefficient ideal is maximal. -/
instance spanMapCX.isMaximal {σ : Type v} (m : Ideal R) [m.IsMaximal] :
    (spanMapCX σ m).IsMaximal :=
  Ideal.comap_isMaximal_of_surjective (constantCoeff : MvPolynomial σ R →+* R)
    (fun r ↦ ⟨C r, constantCoeff_C σ r⟩)

end MvPolynomial
