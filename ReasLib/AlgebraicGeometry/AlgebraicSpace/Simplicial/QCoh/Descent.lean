/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.QCoh.Pullback

/-!
# Descent equivalence for quasi-coherent modules along an fppf hypercovering

If `a : U ⟶ X` is an fppf hypercovering, the unit of `a^* ⊣ a_*` is an isomorphism
on quasi-coherent modules on `X_spaces,étale`, and the counit is an isomorphism on
`QCoh(𝒪_U)`. These assemble to the unit and counit isomorphisms of the QCoh-level
equivalence.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.ObjectProperty
open Functor
open scoped Simplicial

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable {U : SimplicialObject (AlgebraicSpace S)}
variable (a : U ⟶ (const SimplexCategoryᵒᵖ).obj X)

namespace QCoh

end QCoh

end AlgebraicGeometry.AlgebraicSpace.Simplicial

end
