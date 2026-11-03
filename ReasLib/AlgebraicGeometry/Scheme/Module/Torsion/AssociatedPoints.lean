/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Torsion.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Module.AssociatedPoints.Support
public import ReasLib.AlgebraicGeometry.Scheme.Module.EmbeddedPoints.Serre
public import ReasLib.RingTheory.Ideal.AssociatedPrime.TorsionFree

/-!
# Torsion-free scheme modules and associated points

This file characterizes nonzero coherent torsion-free modules on locally Noetherian integral
schemes through their associated points, support, embedded associated points, and Serre's
condition `(S_1)`.
-/

@[expose] public section

open AlgebraicGeometry
open AlgebraicGeometry.RingedSpace
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
variable (ℱ : X.Modules) [ℱ.IsCoherent]

namespace IsTorsionFree

end IsTorsionFree

namespace associatedPoints

end associatedPoints

namespace IsTorsionFree

end IsTorsionFree

end AlgebraicGeometry.Scheme.Modules
