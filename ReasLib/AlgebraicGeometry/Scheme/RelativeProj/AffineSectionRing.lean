/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GradedAlgebraSections
public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# The actual graded section algebra for an affine relative-Proj model

The ring is the direct sum of the nonnegative global sections. Scalar action
and grading are built from those same components. The degree-zero piece is
not assumed to equal the base ring.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry Opposite
open SheafOfModules.RingedSite
open scoped DirectSum
noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.RelativeProjAffineSectionRing

variable {S : Scheme.{u}} (𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf) [𝒜.IsCommutative]

/-- The actual base ring of global functions. -/
abbrev baseRing (S : Scheme.{u}) : CommRingCat.{u} := S.presheaf.obj (op ⊤)

/-- The actual direct sum of homogeneous global sections. -/
abbrev ring : Type u := RingedSpace.GradedAlgebraSections.ring 𝒜

end AlgebraicGeometry.Scheme.RelativeProjAffineSectionRing
