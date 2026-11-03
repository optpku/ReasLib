/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.IsomorphismClasses
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Hypersurface
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.CanonicalAlgebra
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.TwistCohomology.Naturality
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Delta
public import ReasLib.AlgebraicGeometry.Scheme.Module.ClosedImmersion.Exact
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal

/-!
# Structure-sheaf cohomology of projective hypersurfaces

The multiplication-restriction complex, pushforward comparison, and vanishing in degrees
`q` with `0 < q` and `n ≤ q` hold for every homogeneous form. Short exactness,
intermediate-degree vanishing, and the cokernel and top-degree identifications require
the form to be a nonzerodivisor.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace.Hypersurface

/-- The pushforward `i_* O_X` of the structure sheaf of the hypersurface. -/
def pushforwardStructure {A : Type u} [CommRing A] (n d : ℕ)
    (F : MvPolynomial (Fin (n + 1)) A) (hF : F ∈ ProjectiveSpace.grading A n d) :
    (ProjectiveSpace.scheme A n).Modules :=
  (Scheme.Modules.pushforward (closedImmersion n d F hF)).obj
    (SheafOfModules.unit (scheme n d F hF).ringCatSheaf)

variable {A : Type u} [CommRing A] (n d : ℕ)
variable (F : MvPolynomial (Fin (n + 1)) A) (hF : F ∈ ProjectiveSpace.grading A n d)

end AlgebraicGeometry.ProjectiveSpace.Hypersurface
