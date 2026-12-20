/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.RingTheory.MvPolynomial.UniversalPolynomialSystem
public import Mathlib.AlgebraicGeometry.Spec
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# The universal polynomial system as a family of schemes

The spectrum of the universal coefficient ring parametrizes the coefficients.
The spectrum of the quotient coordinate ring gives the family of solutions to
the universal equations. The projection to the coefficient scheme is induced
by the algebra map from the coefficient ring to the quotient coordinate ring.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry.Scheme.Hom.FiniteType

noncomputable section

namespace UniversalPolynomialSystem

/-- The coefficient scheme given by the spectrum of the universal coefficient ring. -/
abbrev baseScheme (n d : ℕ) : AlgebraicGeometry.Scheme :=
  AlgebraicGeometry.Spec (CommRingCat.of (CoefficientRing n d))

/-- The universal family scheme given by the spectrum of the quotient coordinate ring. -/
abbrev familyScheme (n d : ℕ) : AlgebraicGeometry.Scheme :=
  AlgebraicGeometry.Spec (CommRingCat.of (CoordinateRing n d))

/-- The morphism from the universal family scheme to its coefficient scheme induced by the
algebra map from the universal coefficient ring to the quotient coordinate ring. -/
def projection (n d : ℕ) : familyScheme n d ⟶ baseScheme n d :=
  AlgebraicGeometry.Spec.map
    (CommRingCat.ofHom (algebraMap (CoefficientRing n d) (CoordinateRing n d)))

end UniversalPolynomialSystem
