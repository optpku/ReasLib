/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.DirectSum.NatToInt
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.Algebra.Module.Graded.Left
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.GlobalSections
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.Presentation
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Sections.Tensor
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent
public import stacks_project.Chap27.Lemma_27_8_7_AssociatedSheaf
public import stacks_project.Chap27.Lemma_27_10_2

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory Opposite
open scoped AlgebraicGeometry DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The degree-`d` homogeneous polynomials in `R[T₀, …, Tₙ]`. -/
abbrev polynomialPiece (R : Type u) [CommRing R] (n d : ℕ) : Type u :=
  grading R n d

namespace TwistedSections

end TwistedSections

end AlgebraicGeometry.ProjectiveSpace
