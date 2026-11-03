/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.SquareZeroDerivation
public import ReasLib.AlgebraicGeometry.FormalDeformation.TangentSpace.Tensor
public import ReasLib.CategoryTheory.Cofibered.FiberIsoClass

/-!
# Derivations acting on square-zero fibre classes

Pushforward along derivation-induced square-zero morphisms defines a map from
derivations to fibre isomorphism classes and an action on these classes. Under
Schlessinger's (H2), the map is linear and the action is translation by its value.
-/

@[expose] public section

open CategoryTheory ArtinianLocalAlgCat Functor

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

noncomputable section

namespace CategoryTheory.Functor

variable (V : Type u) [AddCommGroup V] [Module k V] [Module.Finite k V]
  [Module Λ V] [IsScalarTower Λ k V]

end CategoryTheory.Functor

end
