/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.Functor.OfSequence
public import ReasLib.CategoryTheory.InverseSystem.Sequential
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal

/-!
# Formal objects of a category over `C_Λ`

A formal object of `p : F ⥤ ArtinianLocalAlgCat Λ k` is a complete local base `R`
together with a sequential inverse system in `F` lying over the maximal-adic
truncations of `R`.
-/

@[expose] public section

open CategoryTheory IsLocalRing

universe u v

noncomputable section

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{v} F]

namespace FormalObject

end FormalObject

end
