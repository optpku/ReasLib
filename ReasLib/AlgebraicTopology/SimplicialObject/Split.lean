/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.EpiMono
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 016F

# Split face and degeneracy morphisms

The simplicial identities canonically split every face and degeneracy morphism. This file records
chosen split-epi and split-mono data for simplicial and cosimplicial objects and registers the
corresponding instances for downstream typeclass search.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C]

namespace δ

/-- The selected section of a face morphism: use the degeneracy with the same index, except at
the final face, where the final degeneracy is used. -/
@[stacks 016F "canonical section of a face"]
def section_ (U : SimplicialObject C) {n : ℕ} (i : Fin (n + 2)) :
    U.obj (Opposite.op (SimplexCategory.mk n)) ⟶
      U.obj (Opposite.op (SimplexCategory.mk (n + 1))) :=
  Fin.lastCases (U.σ (Fin.last n)) (fun j ↦ U.σ j) i

end δ

namespace σ

/-- The selected retraction of a degeneracy is the face with the same index. -/
@[stacks 016F "canonical retraction of a degeneracy"]
def retraction (U : SimplicialObject C) {n : ℕ} (i : Fin (n + 1)) :
    U.obj (Opposite.op (SimplexCategory.mk (n + 1))) ⟶
      U.obj (Opposite.op (SimplexCategory.mk n)) :=
  U.δ i.castSucc

end σ

end CategoryTheory.SimplicialObject

namespace CategoryTheory.CosimplicialObject

variable {C : Type u} [Category.{v} C]

namespace σ

/-- The selected section of a codegeneracy is the coface with the same index. -/
@[stacks 016O "canonical section of a codegeneracy"]
def section_ (U : CosimplicialObject C) {n : ℕ} (i : Fin (n + 1)) :
    U.obj (SimplexCategory.mk n) ⟶ U.obj (SimplexCategory.mk (n + 1)) :=
  U.δ i.castSucc

end σ

namespace δ

/-- The selected retraction of a coface morphism: use the codegeneracy with the same index,
except at the final coface, where the final codegeneracy is used. -/
@[stacks 016O "canonical retraction of a coface"]
def retraction (U : CosimplicialObject C) {n : ℕ} (i : Fin (n + 2)) :
    U.obj (SimplexCategory.mk (n + 1)) ⟶ U.obj (SimplexCategory.mk n) :=
  Fin.lastCases (U.σ (Fin.last n)) (fun j ↦ U.σ j) i

end δ

end CategoryTheory.CosimplicialObject
