/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.DualNumber.Section
public import ReasLib.CategoryTheory.Fibered.InfinitesimalAutomorphisms

/-!
# Infinitesimal automorphisms of a residue-fibre object

A chosen dual-number pushforward in a category cofibered in groupoids has a unique
retraction. Its relative automorphism subgroup is the group of infinitesimal automorphisms
of the residue-fibre object.
-/

@[expose] public section

open CategoryTheory ArtinianLocalAlgCat

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

namespace CategoryTheory.Functor

open Fiber

end CategoryTheory.Functor
