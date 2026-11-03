/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Thin
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import ReasLib.AlgebraicGeometry.FormalDeformation.Predeformation.Over
public import ReasLib.AlgebraicGeometry.FormalDeformation.InfinitesimalAutomorphisms.Comparison
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Pushforward

/-!
# Infinitesimal automorphisms of predeformation categories

Unique residue-fibre isomorphisms canonically identify the infinitesimal
automorphism groups of a predeformation category. These identifications also
compare the group of a residue slice with the group at its base object.
-/

@[expose] public section

open CategoryTheory ArtinianLocalAlgCat Opposite
open Functor Fiber

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

namespace CategoryTheory.Functor

open Chosen

end CategoryTheory.Functor
