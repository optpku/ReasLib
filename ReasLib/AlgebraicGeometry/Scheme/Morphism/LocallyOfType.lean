/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties

/-!
# Scheme morphisms locally satisfying a ring-map property

This file provides the pointwise affine-neighborhood formulation of a property of scheme
morphisms. It is independent of any particular property of ring homomorphisms, so
specializations such as finite type, finite presentation, syntomicity, and finite locally free
morphisms can share one owner.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- A scheme morphism `f : X ⟶ Y` is locally of type `P` when every point of `X` lies in an
affine open `U` mapping into an affine open `V` of `Y`, with `Γ(Y, V) ⟶ Γ(X, U)` satisfying
`P`. -/
@[stacks 01SS]
class LocallyOfType
    (P : {R S : Type u} → [CommRing R] → [CommRing S] → (R →+* S) → Prop)
    {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop where
  property :
    ∀ x : X, ∃ U : X.affineOpens, x ∈ (U : X.Opens) ∧
      ∃ V : Y.affineOpens,
        ∃ e : U ≤ f ⁻¹ᵁ V,
          P (CommRingCat.Hom.hom (f.appLE V U e))

namespace LocallyOfType

end LocallyOfType

variable {X S : Scheme.{u}} {f : X ⟶ S}
variable
  (P : {R T : Type u} → [CommRing R] → [CommRing T] → (R →+* T) → Prop)

end AlgebraicGeometry
