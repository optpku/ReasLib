/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Logic.Relation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Coproduct
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GeometricPoint
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.Pairings
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.Invariant
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.SetTheoretic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.SpacesQuotient
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback

/-!
# Generated pre-equivalence relation

This module constructs, from a pre-relation `j : R ⟶ U ⨯ U` over `B`, the pre-relation
`j_∞ : R_∞ ⟶ U ⨯ U` obtained by first forming `R_1 = R ∐ U ∐ R` with legs `j`, `j_diag`,
and `j_flip`, then iterating fibre products `R_{n+1} = R_1 ×_{s_1, U, t_n} R_n`, and
finally taking the coproduct `R_∞ = ∐_n R_n`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits Opposite
open _root_.Relation (EqvGen)

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.PreRelation

/-- The three summands of `R_1 = R ∐ U ∐ R`: the original arrows, the diagonal, and the flip. -/
inductive StageOneIndex : Type where
  | rel
  | diag
  | flip

variable {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B}

variable (P : PreRelation U)

/-- The three summands `R`, `U`, and `R` of `R_1 = R ∐ U ∐ R`. -/
def stageOneFamily : StageOneIndex → Over B :=
  fun i ↦
    match i with
    | .rel => P.left
    | .diag => U
    | .flip => P.left

end AlgebraicGeometry.AlgebraicSpace.PreRelation
