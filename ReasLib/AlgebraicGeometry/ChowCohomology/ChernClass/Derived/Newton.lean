/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernClass.Derived.EnvelopeDescent
public import ReasLib.AlgebraicGeometry.ChowCohomology.ChernPolynomial.Newton

/-!
# Newton polynomial imports for derived Chern classes

This module re-exports the envelope descent setting for derived Chern
classes and the integral Newton polynomials that express power sums in
terms of elementary symmetric functions. The augmented polynomial family
uses the rank variable in degree zero and the Chern variables in positive
degrees.
-/

@[expose] public section

open CategoryTheory
open scoped BigOperators DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.ChernClass.Derived

end AlgebraicGeometry.ChernClass.Derived
