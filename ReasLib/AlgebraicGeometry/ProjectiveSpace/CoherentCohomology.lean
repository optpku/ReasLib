/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Twist
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Proper
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.CoherentCohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Cohomology.Map
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.EulerCharacteristic

/-!
# Cohomology of coherent sheaves on standard projective space

This file records finiteness and vanishing results for coherent sheaves and their twists on
standard projective space over a Noetherian ring.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.ProjectiveSpace

variable (R : Type u) [CommRing R] [IsNoetherianRing R] (n : ℕ)
variable (ℱ : (scheme R n).Modules) [ℱ.IsCoherent]

namespace Coherent

end Coherent

end AlgebraicGeometry.ProjectiveSpace
