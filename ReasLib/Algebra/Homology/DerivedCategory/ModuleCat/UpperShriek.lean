/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.FiniteType
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction
public import ReasLib.CategoryTheory.Adjunction.Derived.Unbounded

/-!
# Polynomial presentations for upper shriek

A finite polynomial presentation of a ring homomorphism `R →+* A` consists of a
surjection from a polynomial ring in finitely many variables over `R` to `A`.
The surjection agrees with the given homomorphism on coefficients.
`CategoryTheory.ModuleCat.UpperShriek.Presentation` packages these data for the
construction of upper shriek.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.UpperShriek

variable {R A : Type u} [CommRing R] [CommRing A]

/-- A finite polynomial presentation of a ring homomorphism, recording the chosen polynomial variables, compatible map, and surjectivity data. -/
structure Presentation (f : R →+* A) where
  /-- The number of polynomial variables. -/
  n : ℕ
  /-- The chosen surjection from the polynomial ring to the target. -/
  map : MvPolynomial (Fin n) R →+* A
  /-- The presentation map restricts to the original homomorphism on coefficients. -/
  map_comp : map.comp MvPolynomial.C = f
  /-- The chosen presentation map is surjective. -/
  surjective : Function.Surjective map

namespace Presentation

/-- Construct a polynomial presentation from compatible surjection data. -/
def ofSurjection (f : R →+* A) (n : ℕ) (g : MvPolynomial (Fin n) R →+* A)
    (map_comp : g.comp MvPolynomial.C = f) (surjective : Function.Surjective g) :
    Presentation f :=
  { n := n, map := g, map_comp := map_comp, surjective := surjective }

end Presentation

end CategoryTheory.ModuleCat.UpperShriek
