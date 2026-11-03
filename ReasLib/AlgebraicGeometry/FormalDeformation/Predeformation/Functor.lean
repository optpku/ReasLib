/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Logic.Unique
public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation
public import ReasLib.CategoryTheory.Fibered.FiberIsoClassPresheaf.Basic

/-!
# Predeformation functors

A functor `F : ArtinianLocalAlgCat Λ k ⥤ Type v` is a predeformation functor when
its value at `ArtinianLocalAlgCat.residue Λ k` is a singleton.
-/

@[expose] public section

open CategoryTheory

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

namespace CategoryTheory.Functor

end CategoryTheory.Functor
