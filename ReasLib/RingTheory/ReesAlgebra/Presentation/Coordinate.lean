/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.ReesAlgebra.Presentation
public import ReasLib.RingTheory.MvPolynomial.Coordinate

/-!
# Coordinate Rees presentation

This leaf specializes the generic pair-relation presentation to the ideal of
variables in a polynomial ring.  The coordinate case is the linear-type case:
the quotient map is an isomorphism, while the generic presentation layer makes
no such claim.
-/

@[expose] public section

noncomputable section

universe u

open MvPolynomial

namespace ReesAlgebra.Presentation.Coordinate

variable {R : Type u} [CommRing R]

/-! ## Coordinate data and presentation -/

/-- Stacks tag `0G8Q`: the outer polynomial ring for the coordinate Rees presentation. -/
@[stacks 0G8Q "coordinate Rees presentation polynomial ring"]
abbrev ambient (n : ℕ) :=
  MvPolynomial (Fin n) (MvPolynomial.Coordinate.base (R := R) n)

/-- Stacks tag `0G8Q`: the coordinate family of generators of the variable ideal. -/
@[stacks 0G8Q "coordinate Rees presentation generators"]
abbrev generator (n : ℕ) : Fin n → MvPolynomial.Coordinate.center (R := R) n :=
  MvPolynomial.Coordinate.generator (R := R) n

/-- Stacks tag `0G8Q`: the coordinate pair relation. -/
@[stacks 0G8Q "coordinate Rees presentation relation"]
abbrev relation (n : ℕ) (i j : Fin n) :=
  ReesAlgebra.Presentation.relation (generator (R := R) n) i j

/-- Stacks tag `0G8Q`: the coordinate relation ideal. -/
@[stacks 0G8Q "coordinate Rees presentation relation ideal"]
abbrev relationIdeal (n : ℕ) :=
  ReesAlgebra.Presentation.relationIdeal (generator (R := R) n)

/-- Stacks tag `0G8Q`: the quotient by the coordinate pair relations. -/
@[stacks 0G8Q "coordinate Rees presentation quotient"]
abbrev Quotient (n : ℕ) :=
  ReesAlgebra.Presentation.Quotient (generator (R := R) n)

/-! ## Explicit inverse by monomial straightening -/

/-- Select up to `e` factors from a monomial, in increasing coordinate order. -/
@[expose] def splitExponent {n : ℕ} (e : ℕ) (d : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.onFinset Finset.univ
    (fun i ↦ min (d i) (e - ∑ j ∈ Finset.univ.filter (fun j ↦ j < i), d j))
    (by simp)

/-- Lift a coefficient of Rees degree `e` by splitting each coordinate monomial into
base and presentation variables. -/
@[expose] def coefficientLift (n e : ℕ) (p : MvPolynomial.Coordinate.base (R := R) n) :
    ambient (R := R) n :=
  ∑ d ∈ p.support,
    monomial (splitExponent e d) (monomial (d - splitExponent e d) (p.coeff d))

end ReesAlgebra.Presentation.Coordinate
