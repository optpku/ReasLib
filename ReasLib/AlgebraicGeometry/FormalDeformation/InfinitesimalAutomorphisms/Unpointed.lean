/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.InfinitesimalAutomorphisms.Predeformation
public import ReasLib.AlgebraicGeometry.FormalDeformation.InfinitesimalAutomorphisms.Map

/-!
# Unpointed infinitesimal vector spaces

Infinitesimal automorphisms of a predeformation category satisfying the
Rim-Schlessinger condition form a vector space, functorial in based functors.
-/

@[expose] public section

noncomputable section

open CategoryTheory ArtinianLocalAlgCat Functor BasedCategory
open scoped Bicategory BasedFunctor
open Fiber
open Functor.Chosen

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {E : Type v} [Category.{w} E]

namespace CategoryTheory.Functor

end CategoryTheory.Functor

namespace CategoryTheory.BasedFunctor

variable {X Y : Type v} [Category.{w} X] [Category.{w} Y]

end CategoryTheory.BasedFunctor
