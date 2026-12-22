/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-! Last vertices and connecting edges for simplicial descent. -/

@[expose] public section
open CategoryTheory
open scoped Simplicial

noncomputable section
namespace CategoryTheory.SimplicialSites

/-- The last-vertex operator `τ^n_n : ⦋0⦌ ⟶ n`, sending `0` to `Fin.last n.len`. -/
def vertexOp (n : SimplexCategory) : ⦋0⦌ ⟶ n :=
  SimplexCategory.const ⦋0⦌ n (Fin.last n.len)

/-- The edge operator `τ^m_{φ(n)m} : ⦋1⦌ ⟶ m`, sending `0` to `φ (last n)` and `1` to
`last m`. -/
def edgeOp {n m : SimplexCategory} (φ : n ⟶ m) : ⦋1⦌ ⟶ m :=
  SimplexCategory.mkOfLe (φ.toOrderHom (Fin.last n.len)) (Fin.last m.len) (Fin.le_last _)

end CategoryTheory.SimplicialSites
