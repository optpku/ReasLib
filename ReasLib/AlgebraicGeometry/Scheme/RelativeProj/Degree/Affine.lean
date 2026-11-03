/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.RepresentedBy
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.DegreeOpen
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GradedAlgebraSections
public import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Degree.Quadruple

/-!
# Affine representability of fixed-degree relative projective functors

Over an affine base, the functor associated to fixed-degree relative projective quadruples is
represented by the corresponding fixed-degree open in the projective spectrum of the graded
global-section ring.
-/

@[expose] public section

open CategoryTheory Opposite
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeProjDegreeFunctor

variable {S : Scheme.{u}}
variable (𝒜 : GradedAlgebraSheaf.{u, u} S.sheaf)
variable (d : ℕ)

end AlgebraicGeometry.Scheme.RelativeProjDegreeFunctor
