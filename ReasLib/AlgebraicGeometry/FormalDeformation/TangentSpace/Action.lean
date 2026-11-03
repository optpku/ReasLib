/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Derivation.Basic
public import ReasLib.AlgebraicGeometry.FormalDeformation.DualNumber.Action
public import ReasLib.AlgebraicGeometry.FormalDeformation.TangentSpace
public import ReasLib.CategoryTheory.Cofibered.Fiber
public import ReasLib.CategoryTheory.Functor.IsomorphismClasses

/-!
# Derivation action on tangent spaces

Pushforward along derivation-induced dual-number endomorphisms acts on the tangent
space of a predeformation category.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace CategoryTheory.Functor

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{v} F]

noncomputable section

end

end CategoryTheory.Functor
