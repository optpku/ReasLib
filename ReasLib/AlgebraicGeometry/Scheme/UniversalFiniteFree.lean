/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Spec
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Basic
public import ReasLib.RingTheory.Algebra.UniversalFiniteFree

/-!
# The universal finite free family of affine schemes

For each positive rank, the spectrum of the coefficient ring is the base scheme
and the spectrum of the universal finite free algebra is the family scheme.
The projection is induced by the structure map from the coefficient ring to the
universal algebra.
-/

@[expose] public section

open CategoryTheory

noncomputable section

namespace UniversalFiniteFreeAlgebra

/-- The affine base scheme `X_d = Spec(A_d)` of the universal finite free algebra. -/
abbrev baseScheme (d : ℕ+) : AlgebraicGeometry.Scheme :=
  AlgebraicGeometry.Spec (CommRingCat.of (CoefficientRing d))

/-- The affine family scheme `Y_d = Spec(B_d)` of the universal finite free algebra. -/
abbrev familyScheme (d : ℕ+) : AlgebraicGeometry.Scheme :=
  AlgebraicGeometry.Spec (CommRingCat.of (UniversalAlgebra d))

/-- The universal finite free projection, obtained by applying `Spec.map` to the algebra map. -/
def projection (d : ℕ+) : familyScheme d ⟶ baseScheme d :=
  AlgebraicGeometry.Spec.map (structureMap d)

end UniversalFiniteFreeAlgebra
