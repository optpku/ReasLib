/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra.Product
public import ReasLib.AlgebraicGeometry.FormalDeformation.FlatAlgebra.DualNumber
public import ReasLib.AlgebraicGeometry.FormalDeformation.Differential

/-!
# Tangent spaces of equibased algebra deformation products

The projection of equibased deformation families is a predeformation category,
and its tangent space is identified with the product of the factor tangent spaces.
-/

@[expose] public section

open CategoryTheory Functor
open scoped BasedFunctor

universe u

noncomputable section

namespace FlatAlgebraCat

variable (Λ k : Type u) [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {ι : Type u}
variable {R : ι → Type u} [∀ i, CommRing (R i)] [∀ i, Algebra k (R i)]

end FlatAlgebraCat

end
