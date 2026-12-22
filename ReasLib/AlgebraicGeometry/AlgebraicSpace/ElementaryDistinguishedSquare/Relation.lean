/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Product
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Coproduct
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism
public import Mathlib.CategoryTheory.CommSq
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Closed.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Atlas.Input
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FieldPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Diagonal

/-!
# Étale equivalence relation for an elementary distinguished square

The quotient algebraic space is defined by the étale equivalence
relation `R` on `U ⊔ V` whose five summands are `U`, `V'`, `V'`, `V`, and the
off-diagonal complement of `Δ_{V'/U}`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsElementaryDistinguishedSquare

variable {S : Scheme.{u}}

/-- The `Fin 2`-indexed family with values `U` and `V`. -/
def uvSummand (U V : AlgebraicSpace S) (i : Fin 2) : AlgebraicSpace S :=
  match i with
  | 0 => U
  | 1 => V

/-- The family of maps from the summands of `U ⊔ V` into `B`. -/
def uvHom {U V B : AlgebraicSpace S} (hU : U ⟶ B) (hV : V ⟶ B) :
    (i : Fin 2) → uvSummand U V i ⟶ B :=
  fun i ↦ match i with
    | 0 => hU
    | 1 => hV

end AlgebraicGeometry.AlgebraicSpace.IsElementaryDistinguishedSquare
