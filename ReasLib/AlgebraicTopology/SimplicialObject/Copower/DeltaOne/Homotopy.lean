/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Copower.DeltaOne.Endpoint
public import ReasLib.CategoryTheory.Functor.IndexedCoproduct.HomFamily
public import ReasLib.AlgebraicTopology.SimplicialObject.Copower.Homotopy

/-!
@stack 019K

# Cylinder homotopies for the simplicial-interval copower

This module packages maps out of the simplicial cylinder with their endpoint laws and identifies
them with the canonical combinatorial simplicial homotopies.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

universe w v u

namespace CategoryTheory.SimplicialObject.copower.deltaOne

variable {C : Type u} [Category.{v} C]

namespace Homotopy

variable {X Y : SimplicialObject C} {a b : X ⟶ Y}
variable [HasCopower (Δ[1] : SSet.{w}) X]

/-- The compatible cylinder family reconstructed from a combinatorial homotopy, evaluated at
a simplex of `Δ[1]`. -/
@[stacks 019L "combinatorial homotopy cylinder family"]
noncomputable def ofCombinatorial.family (H : SimplicialObject.Homotopy a b)
    (n : SimplexCategory) (i : (Δ[1] : SSet.{w}).obj (op n)) :
    X.obj (op n) ⟶ Y.obj (op n) :=
  match n with
  | .mk 0 =>
      SSet.stdSimplex.objMk₁Cases
        (a.app (op ⦋0⦌)) (b.app (op ⦋0⦌))
        (fun j : Fin 0 ↦ Fin.elim0 j) i
  | .mk (m + 1) =>
      SSet.stdSimplex.objMk₁Cases
        (a.app (op ⦋m + 1⦌)) (b.app (op ⦋m + 1⦌))
        (fun l ↦ X.δ (n := m) l.castSucc ≫ H.h (n := m) l) i

namespace ofCombinatorial.family

end ofCombinatorial.family

/-- The reconstructed components as a simplex-indexed copower Hom family. -/
@[stacks 019L "combinatorial homotopy Hom family"]
noncomputable def ofCombinatorial.homFamily (H : SimplicialObject.Homotopy a b) :
    Functor.indexedCoprod.HomFamily (Δ[1] : SSet.{w}) X Y :=
  fun Δ i ↦ ofCombinatorial.family H Δ.unop i

namespace equiv

end equiv

end Homotopy

end CategoryTheory.SimplicialObject.copower.deltaOne
