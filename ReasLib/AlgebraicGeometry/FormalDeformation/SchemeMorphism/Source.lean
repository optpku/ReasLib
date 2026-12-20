/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.Scheme
public import ReasLib.AlgebraicGeometry.FormalDeformation.SchemeMorphism
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic

/-!
# Source projection of scheme morphism deformations

Forgetting a flat scheme morphism to its source induces a functor on residue
slices that preserves the Artinian local base strictly.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor
open scoped AlgebraicGeometry BasedFunctor

noncomputable section

universe u

namespace FlatSchemeMorphismCat

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

/-- The source pair `(A, X)` attached to a morphism pair `(A, X ⟶ Y)`. -/
def sourceObj (P : FlatSchemeMorphismCat Λ k) : FlatSchemeCat Λ k :=
  FlatSchemeCat.of P.base P.source P.sourceOver (sourceFlat P)

variable (Λ k)

end FlatSchemeMorphismCat

end
