/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.Point.Refinement.StageDiagram.Basic

/-!
# Sequential refinement-stage diagrams

This file builds a lower stage diagram from successive refinement maps indexed by `ℕ`.
-/

@[expose] public section

open CategoryTheory Limits Opposite

noncomputable section

universe u v r

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered

variable {C : Type u} [Category.{v} C]

namespace DirectedPreorderSystem.StageDiagram.Sequential

/-- The refinement obtained by composing the successive maps of a sequence from stage `n` to
any later stage `m`.  This is the reusable data owner for countable directed-union constructions;
the coherence statements below are confined to propositions. -/
noncomputable def map
    (A : ℕ → DirectedPreorderSystem.{u, v, r} C)
    (step : ∀ n, OrderedRefinement (A n).diagram (A (n + 1)).diagram)
    {n m : ℕ} (h : n ≤ m) :
    OrderedRefinement (A n).diagram (A m).diagram :=
  Nat.leRecOn (C := fun m => OrderedRefinement (A n).diagram (A m).diagram) h
    (fun {k} H => H.comp (step k))
    (OrderedRefinement.id (A n).diagram)

end DirectedPreorderSystem.StageDiagram.Sequential

end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
