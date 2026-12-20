/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.MvPolynomial.AlgebraicSet

/-!
# Constructible sets in affine space

For a field `k`, `MvPolynomial.nonvanishingSet` consists of the points of
`σ → k` where a given polynomial evaluates to a nonzero value.
`MvPolynomial.IsBasicConstructible` describes the intersection of an algebraic
set with such a locus, and `MvPolynomial.IsConstructible` describes a finite
union of these intersections.
-/

@[expose] public section

universe u v

open scoped Function

namespace MvPolynomial

section

variable {σ : Type v} {k : Type u} [Field k]

/-- The nonvanishing locus of a polynomial `f`, as a subset of `σ → k`. -/
def nonvanishingSet (f : MvPolynomial σ k) : Set (σ → k) :=
  {x | aeval x f ≠ 0}

/-- A basic constructible piece is an algebraic set cut by a polynomial nonvanishing locus. -/
def IsBasicConstructible (s : Set (σ → k)) : Prop :=
  ∃ (Z : Set (σ → k)) (f : MvPolynomial σ k), IsAlgebraicSet Z ∧ s = Z ∩ nonvanishingSet f

/-- A subset of `σ → k` is constructible when it is a finite union of basic constructible pieces. -/
def IsConstructible (s : Set (σ → k)) : Prop :=
  ∃ (ι : Type u) (_ : Finite ι) (E : ι → Set (σ → k)),
    s = (⋃ i, E i) ∧ ∀ i, IsBasicConstructible (E i)

end

namespace IsConstructible

end IsConstructible

end MvPolynomial
