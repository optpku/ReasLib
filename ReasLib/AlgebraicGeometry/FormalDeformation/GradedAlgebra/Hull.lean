/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.GradedAlgebra.Tangent
public import ReasLib.AlgebraicGeometry.FormalDeformation.GradedAlgebra.RimSchlessinger
public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.IsoClass

/-!
# Hulls of isomorphism classes of graded-algebra deformations

In the classical case, if `P` is a finitely generated graded `k`-algebra, the
set-valued functor of isomorphism classes of objects of `Def_P` admits a hull.
-/

@[expose] public section

open CategoryTheory Functor

noncomputable section

universe u

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable (Λ)

namespace FiniteProjectiveGradedAlgebraCat

end FiniteProjectiveGradedAlgebraCat
