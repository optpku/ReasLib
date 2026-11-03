/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.ToIsoClass.Equivalence
public import ReasLib.AlgebraicGeometry.FormalDeformation.InfinitesimalAutomorphisms.Vanishing
public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.Over
import Mathlib.Tactic.CrossRefAttribute

/-!
# Infinitesimal vanishing and setoid residue slices
-/

@[expose] public section

open CategoryTheory
open Functor Fiber ArtinianLocalAlgCat
open scoped BasedFunctor

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

namespace CategoryTheory.Functor

end CategoryTheory.Functor
