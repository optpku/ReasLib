/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Endpoints of the simplicial interval

This module owns the constant endpoint endomorphisms and endpoint simplices of `Δ[1]`. It also
assembles the two endpoint maps into the canonical monomorphism `X ⨿ X ⟶ X ⊗ Δ[1]`, avoiding
repeated reconstruction of the coproduct presentation in homotopy lifting arguments.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open SSet (ι₀ ι₁)
open scoped MonoidalCategory Simplicial

universe u

namespace SSet

namespace deltaOne

/-- The constant endomorphism of `Δ[1]` with value the vertex `i`. -/
@[stacks 019O "constant endomorphism of the simplicial interval"]
noncomputable def const (i : Fin 2) :
    (Δ[1] : SSet.{u}) ⟶ Δ[1] :=
  SSet.const (stdSimplex.obj₀Equiv.symm i)

/-- The canonical `i`-endpoint simplex in each degree of the simplicial interval. -/
@[stacks 019O "endpoint simplex of the simplicial interval"]
noncomputable def endpoint (i : Fin 2) (m : SimplexCategoryᵒᵖ) :
    (Δ[1] : SSet.{u}).obj m :=
  stdSimplex.const 1 i m

namespace const

end const

end deltaOne

/-- The union of the two endpoint subcomplexes inside the simplicial cylinder `X ⊗ Δ[1]`.
This is the subcomplex presentation of `X ⊗ ∂Δ[1]`. -/
@[stacks 08NS "simplicial-cylinder endpoint subcomplex"]
def endpointSubcomplex (X : SSet.{u}) : (X ⊗ Δ[1]).Subcomplex :=
  (⊥ : X.Subcomplex).unionProd ∂Δ[1]

/-- The inclusion of the two endpoints into the simplicial cylinder `X ⊗ Δ[1]`. -/
@[stacks 08NS "simplicial-cylinder endpoint inclusion"]
noncomputable def endpointInclusion (X : SSet.{u}) : X ⨿ X ⟶ X ⊗ Δ[1] :=
  coprod.desc (ι₀ : X ⟶ X ⊗ Δ[1]) ι₁

namespace endpointInclusion

end endpointInclusion

end SSet
