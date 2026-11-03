/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Extension.Presentation.Submersive
public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

@[expose] public section

universe u v w

open MvPolynomial

namespace Algebra.SquarePresentation

/-- The naive pre-submersive presentation of a quotient of `R[x₁,…,xₙ]` by
`n` polynomials. -/
noncomputable def naive {R : Type u} [CommRing R] (n : ℕ)
    (f : Fin n → MvPolynomial (Fin n) R) :
    PreSubmersivePresentation R (MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range f))
      (Fin n) (Fin n) :=
  PreSubmersivePresentation.naive (fun i : Fin n ↦ i) Function.injective_id

/-- The submersive presentation associated to a square polynomial presentation
whose Jacobian is a unit in the quotient algebra. -/
noncomputable def submersive {R : Type u} [CommRing R] (n : ℕ)
    (f : Fin n → MvPolynomial (Fin n) R) (hjac : IsUnit (naive n f).jacobian) :
    SubmersivePresentation R (MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range f))
      (Fin n) (Fin n) where
  toPreSubmersivePresentation := naive n f
  jacobian_isUnit := hjac

end Algebra.SquarePresentation
