/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Group.Subgroup.Map
public import ReasLib.CategoryTheory.Fibered.Fiber.Isomorphism
public import ReasLib.AlgebraicGeometry.FormalDeformation.InfinitesimalAutomorphisms.TangentSpace

/-!
# Identity-tangent comparison under residue pushforward

A specified residue-field pushforward induces a canonical comparison of
selected dual-number pushforwards. Conjugation restricts to the identity-tangent
subgroups and is linear for their canonical vector-space structures.
-/

@[expose] public section

noncomputable section

open CategoryTheory hiding Linear
open ArtinianLocalAlgCat

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

namespace CategoryTheory.Functor

open Fiber Chosen

end CategoryTheory.Functor
