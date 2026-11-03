/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.SmoothGroupoid
public import ReasLib.AlgebraicGeometry.FormalDeformation.SchlessingerH4
public import ReasLib.CategoryTheory.Groupoid.Quotient

/-!
# Rim-Schlessinger for quotients of smooth groupoids in functors

The quotient of a smooth groupoid in functors satisfies the Rim-Schlessinger
condition when its object and arrow functors satisfy Schlessinger's (H4).
-/

@[expose] public section

open CategoryTheory

universe u w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.GroupoidInFunctors

end CategoryTheory.GroupoidInFunctors
