/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.BasicOpen
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.Associated.Functorial
public import ReasLib.Algebra.Module.Graded.TensorProduct.NatInt
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Stalk.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk.Sheafification
public import ReasLib.RingTheory.Localization.TensorProduct
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections

/-!
# Multiplication of twists on projective space

This file constructs multiplication of the canonical twisting sheaves on standard projective
space and the induced linear maps on global sections.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open Opposite
open TopologicalSpace
open scoped AlgebraicGeometry TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace

set_option maxHeartbeats 1000000

/-- The homogeneous coordinate ring of standard projective `n`-space. -/
abbrev polynomialRing (R : Type u) [CommRing R] (n : ℕ) :=
  MvPolynomial (Fin (n + 1)) R

/-- The integer-indexed regular grading of the homogeneous coordinate ring of standard
projective space. -/
abbrev regularGrading (R : Type u) [CommRing R] (n : ℕ) :
    ℤ → Submodule ℤ (polynomialRing R n) :=
  fun i ↦ (DirectSum.Decomposition.natToIntGrading (grading R n) i).restrictScalars ℤ

end AlgebraicGeometry.ProjectiveSpace
