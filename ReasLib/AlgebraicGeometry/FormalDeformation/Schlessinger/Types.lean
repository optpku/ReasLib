/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.AlgebraicGeometry.FormalDeformation.Schlessinger

/-!
# Set-valued Schlessinger conditions

For a set-valued functor on Artinian local algebras, the pullback comparison
maps give the set-theoretic forms of Schlessinger's conditions.
-/

@[expose] public section

open CategoryTheory Limits ArtinianLocalAlgCat Opposite

universe u v

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.Functor

end CategoryTheory.Functor
