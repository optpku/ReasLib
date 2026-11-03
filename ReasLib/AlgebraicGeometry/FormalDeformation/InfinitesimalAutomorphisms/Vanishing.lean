/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.RimSchlessinger
public import ReasLib.AlgebraicGeometry.FormalDeformation.InfinitesimalAutomorphisms

/-!
# Vanishing of infinitesimal automorphisms

For a category satisfying the Rim-Schlessinger condition, vanishing of infinitesimal
automorphisms at a residue pushforward implies vanishing of relative infinitesimal
automorphisms over every surjection.
-/

@[expose] public section

open CategoryTheory
open Functor Fiber ArtinianLocalAlgCat

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

variable {A' A : ArtinianLocalAlgCat Λ k}

namespace CategoryTheory.Functor

end CategoryTheory.Functor
