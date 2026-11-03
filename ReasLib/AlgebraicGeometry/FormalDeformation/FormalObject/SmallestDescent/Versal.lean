/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.SmallestDescent
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.PowerSeries

/-!
# Versality of smallest descents

Smallest descents of versal formal objects exhibit the target base as a finite
power series extension of the source base, and the source formal object is
versal as well.
-/

@[expose] public section

open CategoryTheory
open CompleteLocalAlgCat
open Functor

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type (u + 1)} [Category.{u + 1} F]

namespace FormalObject.Hom.IsSmallestDescent

end FormalObject.Hom.IsSmallestDescent
