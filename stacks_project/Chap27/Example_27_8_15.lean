/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.AffineOpen
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

variable {A : Type u} [CommRing A]
variable (U : (Spec (.of A)).Opens)

#check (MvPolynomial.standardGrading Unit A :
  ℕ → Submodule A (MvPolynomial Unit A))

#check (AlgebraicGeometry.AffineOpenProj.generatorSet U :
  Set (MvPolynomial Unit A))

#check (AlgebraicGeometry.AffineOpenProj.subalgebra U :
  Subalgebra A (MvPolynomial Unit A))

#check (AlgebraicGeometry.AffineOpenProj.grading U :
  ℕ → Submodule A (AlgebraicGeometry.AffineOpenProj.subalgebra U))

#check (AlgebraicGeometry.AffineOpenProj.instGradedMonoid U :
  SetLike.GradedMonoid (AlgebraicGeometry.AffineOpenProj.grading U))

/- Example 27.8.15: the projective spectrum of the generated graded subalgebra is canonically
isomorphic to the given open subscheme of the affine spectrum. -/

