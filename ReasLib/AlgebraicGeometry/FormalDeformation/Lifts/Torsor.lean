/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Torsor.Defs
public import ReasLib.AlgebraicGeometry.FormalDeformation.Lifts.Tangent
public import ReasLib.AlgebraicGeometry.FormalDeformation.Lifts.SquareZero
public import ReasLib.AlgebraicGeometry.FormalDeformation.SelfPullbackLifts
public import ReasLib.AlgebraicGeometry.FormalDeformation.RimSchlessinger.Schlessinger

/-!
# Tangent tensor actions and torsors on deformation lifts

For a surjection with maximal-ideal-annihilated kernel, the self-pullback
comparison defines an action and a difference on lift classes. The acting
module is the residue-slice tangent space tensored with the kernel.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open Functor Fiber ArtinianLocalAlgCat IsLocalRing
open scoped TensorProduct

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

variable {A' A : ArtinianLocalAlgCat Λ k}

namespace CategoryTheory.Functor

end CategoryTheory.Functor
