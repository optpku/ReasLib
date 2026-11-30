/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.Basic.Countable.Small
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Basic
public import ReasLib.CategoryTheory.Fibered.InGroupoids.Elements
public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal

/-!
# Set-valued completion of a functor on `C_Λ`

The completion of `F : ArtinianLocalAlgCat Λ k ⥤ Type w` is the functor
`typesCompletion F : CompleteLocalAlgCat Λ k ⥤ Type w` sending a complete
local algebra `S` to the inverse limit of `F` on the maximal-adic truncations
of `S`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits IsLocalRing Opposite

universe u w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CompleteLocalAlgCat

end CompleteLocalAlgCat

namespace CategoryTheory.Functor

end CategoryTheory.Functor
