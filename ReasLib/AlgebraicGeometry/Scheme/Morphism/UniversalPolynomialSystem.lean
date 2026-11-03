/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.MvPolynomial.UniversalPolynomialSystem
public import Mathlib.AlgebraicGeometry.Spec
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.QuasiFinite.Locus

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
