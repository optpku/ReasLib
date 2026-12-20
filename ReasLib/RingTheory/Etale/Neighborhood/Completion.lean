/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.RingTheory.AdicCompletion.AtPrime
public import ReasLib.RingTheory.Etale.Neighborhood

@[expose] public section

/-!
# Completed local maps of etale neighborhoods

An etale neighborhood already contains the selected point and its lying-over
proof. This file packages the induced map of completed local rings so callers
only supply the neighborhood.
-/

universe u v

namespace PrimeSpectrum.EtaleNeighborhood

/-- The structural algebra map from an etale neighborhood to the completed
local ring at its selected point. -/
@[stacks 0CAR "etale neighborhood map to the completed local ring"]
noncomputable abbrev toCompletedLocalRing
    {R : Type u} [CommRing R] {p : PrimeSpectrum R}
    (U : EtaleNeighborhood.{u, v} p) :
    U.carrier →ₐ[R] CompletedLocalRing U.point :=
  IsScalarTower.toAlgHom R U.carrier (CompletedLocalRing U.point)

end PrimeSpectrum.EtaleNeighborhood
