/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.DualNumberPullback
public import ReasLib.AlgebraicGeometry.FormalDeformation.Schlessinger

/-!
# Sections over dual-number pullbacks

For a cofibered category satisfying Schlessinger's second condition, a
commutative square over the dual-number pullback admits a section exactly when
the lower morphism lifts through the dual-number leg.
-/

@[expose] public section

open CategoryTheory ArtinianLocalAlgCat

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

namespace CategoryTheory.Functor

end CategoryTheory.Functor
