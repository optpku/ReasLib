/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.DualObstruction.NaiveCotangent
public import ReasLib.AlgebraicGeometry.GroupoidsOver.VersalAt
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect

/-!
# Versality for dual obstruction data

Pointwise versality for an affine object with dual obstruction data, and its
spread from a closed finite-type point to an open neighbourhood.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} [IsLocallyNoetherian S]
variable {X : GroupoidsOver S} 

namespace DualObstruction

end DualObstruction

end AlgebraicGeometry.GroupoidsOver
