/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Module.Basic
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.DualNumberUnder
public import ReasLib.AlgebraicGeometry.FormalDeformation.AutomorphismFunctor

/-!
# Identity-tangent spaces of automorphism functors

The identity-restriction subgroup of dual-number automorphisms carries the
pullback-defined addition and epsilon-scaling action. Under the
Rim-Schlessinger condition these give a vector space whose addition equals
automorphism multiplication. Mathlib's multiplication of automorphisms reverses
categorical composition order; commutativity makes the two conventions agree.
-/

@[expose] public section

noncomputable section

open CategoryTheory hiding Linear
open CategoryTheory.Limits
open ArtinianLocalAlgCat

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

namespace CategoryTheory.Functor

open Fiber Chosen ArtinianLocalAlgCat

end CategoryTheory.Functor
