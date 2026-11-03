/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Fiber
public import ReasLib.AlgebraicGeometry.FormalDeformation.InfinitesimalAutomorphisms.Module

/-!
# Induced k-linear maps on infinitesimal automorphisms

A morphism of categories cofibered in groupoids over `ArtinianLocalAlgCat Λ k`
induces a map of infinitesimal automorphism groups at a residue-fibre object.
Under (RS) this map is `k`-linear.
-/

@[expose] public section

noncomputable section

open CategoryTheory ArtinianLocalAlgCat Functor BasedCategory
open scoped Bicategory
open Fiber

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F G : Type v} [Category.{w} F] [Category.{w} G]

namespace CategoryTheory.BasedFunctor

end CategoryTheory.BasedFunctor
