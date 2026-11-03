/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Module.TwistedGlobalSections
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.QuasiCompact
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Twist.DegreeOneCover
public import ReasLib.AlgebraicGeometry.Scheme.Module.GradedSections.Localization.QuasiCompact

/-!
# Twisted global sections on quasi-compact projective spectra

On a quasi-compact projective spectrum, the canonical counit from the associated sheaf of all
twisted global sections reconstructs a quasi-coherent module. Under a degree-one standard-open
cover, its induced map on every homogeneous component is the identity.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.ProjTwistedGlobalSections

variable {A : Type u} [CommRing A]
variable (𝒜 : ℕ → Submodule ℤ A) [GradedAlgebra 𝒜]
variable (F : (Proj 𝒜).Modules)

end AlgebraicGeometry.ProjTwistedGlobalSections
