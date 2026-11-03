/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation
public import ReasLib.AlgebraicGeometry.FormalDeformation.SmoothCategory
public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.Versal
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.PowerSeries
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.Classical
public import ReasLib.RingTheory.Smooth.Adic.Basic

/-!
# Versal bases and unobstructedness

For a predeformation category with a versal formal object over a complete local
base, unobstructedness is equivalent to maximal-ideal-adic formal smoothness of
the structure map into the base. In the classical case these conditions are also
equivalent to a finite-variable power-series presentation of the base over the
coefficient ring.
-/

@[expose] public section

open CategoryTheory IsLocalRing ArtinianLocalAlgCat CompleteLocalAlgCat

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type (u + 1)} [Category.{u + 1} F]

namespace CategoryTheory.Functor

end CategoryTheory.Functor

