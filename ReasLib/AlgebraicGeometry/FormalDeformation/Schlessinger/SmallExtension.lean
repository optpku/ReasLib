/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Schlessinger
public import ReasLib.AlgebraicGeometry.FormalDeformation.SmallExtension
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Factorization

/-!
# Schlessinger's condition (S1) along small extensions

For a category cofibered in groupoids over Artinian local algebras, the
diagram-completion condition along small extensions implies the full condition (S1).
-/

@[expose] public section

open CategoryTheory

universe u v w

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{w} F]

namespace CategoryTheory.Functor

end CategoryTheory.Functor
