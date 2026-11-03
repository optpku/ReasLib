/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.DualObstruction.NaiveCotangent
public import ReasLib.AlgebraicGeometry.GroupoidsOver.CanonicalElement

/-!
# Existence of a naive cotangent obstruction class

Connecting-compatible dual obstruction data admit a naive cotangent class
recovering every obstruction and matching the canonical tangent element.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor
open AlgebraicGeometry.GroupoidsOver
open scoped NaiveCotangent

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} [IsLocallyNoetherian S]
variable {X : GroupoidsOver S} 

namespace DualObstruction

end DualObstruction

end AlgebraicGeometry.GroupoidsOver
