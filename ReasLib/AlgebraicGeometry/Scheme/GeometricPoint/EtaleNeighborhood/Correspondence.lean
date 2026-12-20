/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint
public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Unramified.Fiber

/-!
# The underlying point of a geometric étale neighbourhood

An étale neighbourhood of a geometric point comes with a chosen lift from
the spectrum of the geometric point's field to the neighbourhood.
`EtaleNeighborhood.uniquePoint` is the image of the sole point of that
spectrum under the chosen lift. It lies over the image of the original
geometric point in the base scheme.
-/

open AlgebraicGeometry

universe u

@[expose] public section

noncomputable section

namespace AlgebraicGeometry.Scheme.GeometricPoint.EtaleNeighborhood

variable {S : Scheme.{u}} {s : GeometricPoint S}

/-- The point of a geometric étale neighbourhood lying under its chosen geometric lift. -/
def uniquePoint (U : EtaleNeighborhood s) : U.toEtale.left :=
  U.lift default

end AlgebraicGeometry.Scheme.GeometricPoint.EtaleNeighborhood
