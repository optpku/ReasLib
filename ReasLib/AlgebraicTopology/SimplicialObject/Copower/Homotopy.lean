/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Copower.Functor.Index
public import ReasLib.AlgebraicTopology.SimplicialObject.Homotopy
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Homotopies induced by simplicial copower reindexing

A homotopy between maps of indexing simplicial sets induces a simplicial homotopy between the
corresponding copower reindexing maps. The component map reindexes coproduct summands by the
combinatorial homotopy and applies the matching degeneracy map to the copied simplicial object.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

universe w v u

namespace CategoryTheory.SimplicialObject.copower

variable {C : Type u} [Category.{v} C]
variable {K L : SSet.{w}} (X : SimplicialObject C)
variable [HasCopower K X]
variable [HasCopower L X]
variable {a b : K ⟶ L} (H : SSet.Homotopy a b)

namespace indexHom.homotopy

/-- The component of the copower homotopy induced by an indexing simplicial-set homotopy. -/
@[stacks 019O "component of the induced copower homotopy"]
noncomputable def app {n : ℕ} (i : Fin (n + 1)) :
    (SimplicialObject.copower K X).obj (op ⦋n⦌) ⟶
      (SimplicialObject.copower L X).obj (op ⦋n + 1⦌) :=
  Sigma.map' (H.toSimplicialObjectHomotopy.h i) (fun _ ↦ X.σ i)

end indexHom.homotopy

end CategoryTheory.SimplicialObject.copower
