/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Coproduct
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback

/-!
# Pullbacks and coproducts of algebraic spaces

The pullback of a small coproduct is canonically isomorphic to the coproduct of the pullbacks.
-/

-- Public constructions retain their explicit bodies while their implementation facts stay private.
set_option backward.privateInPublic true

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open AlgebraicGeometry.AlgebraicSpace.ReasLibPullback

universe u v

namespace AlgebraicGeometry.AlgebraicSpace

variable {I : Type v} [Small.{u} I] {S : Scheme.{u}}

/-- Fibre products of a map `Z ⟶ P` with each summand of a family mapping to `P`. -/
abbrev pullbackSummands {P Z : AlgebraicSpace S} {G : I → AlgebraicSpace S}
    (h : ∀ i, G i ⟶ P) (g : Z ⟶ P) : I → AlgebraicSpace S :=
  fun i ↦ pullbackOver (h i) g P.isSheaf P.representableDiagonal

end AlgebraicGeometry.AlgebraicSpace
