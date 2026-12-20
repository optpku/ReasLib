/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.Data.Fin.VecNotation
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Over
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Nonconstant

/-!
# A linear embedding of the complex projective line into projective 5-space

This file constructs the scheme morphism
`ProjectiveSpace.scheme ℂ 1 ⟶ ProjectiveSpace.scheme ℂ 5` induced by the
coordinate substitution `(T 0, T 1, T 2, T 3, T 4, T 5) ↦ (X 0, X 1, 0, 0, 0, 0)`,
and records that it is a nonconstant morphism over `Spec ℂ`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open Scheme.Hom

namespace AlgebraicGeometry.ProjectiveSpace.LinearEmbedding

/-- The linear substitution sending the six homogeneous coordinates of
`scheme ℂ 5` to `(X 0, X 1, 0, 0, 0, 0)` in the homogeneous coordinate ring of
`scheme ℂ 1`. -/
def coordinateImage : Fin (5 + 1) → MvPolynomial (Fin (1 + 1)) ℂ :=
  ![MvPolynomial.X 0, MvPolynomial.X 1, 0, 0, 0, 0]

/-- The ungraded ring homomorphism `ℂ[T 0, …, T 5] →+* ℂ[X 0, X 1]` extending
`coordinateImage`. -/
def ringHom :
    MvPolynomial (Fin (5 + 1)) ℂ →+* MvPolynomial (Fin (1 + 1)) ℂ :=
  MvPolynomial.eval₂Hom (algebraMap ℂ (MvPolynomial (Fin (1 + 1)) ℂ)) coordinateImage

end AlgebraicGeometry.ProjectiveSpace.LinearEmbedding
