/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# The wheel on a five-cycle

`wheelFive` adds a hub adjacent to every vertex of a five-cycle. On
`Option (Fin 5)`, the hub is `none` and the rim vertices are the `some` values.
The adjacency lemmas give the rim and hub cases, and adjacency is decidable.
-/

@[expose] public section

namespace SimpleGraph

section

-- The wheel and its adjacency decider must unfold to the private adjacency relation.
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-- The adjacency relation underlying the wheel graph `W₅`. -/
private def fiveWheelAdj : Option (Fin 5) → Option (Fin 5) → Prop
  | some i, some j => (cycleGraph 5).Adj i j
  | none, some _ => True
  | some _, none => True
  | none, none => False

/-- The wheel adjacency relation is symmetric. -/
private lemma fiveWheelAdj_symm : Std.Symm fiveWheelAdj := by
  constructor
  rintro (_ | i) (_ | j)
  · intro h
    cases h
  · intro _
    trivial
  · intro _
    trivial
  · intro h
    exact h.symm

/-- The wheel adjacency relation has no loops. -/
private lemma fiveWheelAdj_loopless : Std.Irrefl fiveWheelAdj := by
  refine ⟨fun v ↦ ?_⟩
  cases v <;> simp [fiveWheelAdj]

/-- The wheel graph `W₅`, obtained from `C₅` by adjoining the hub `none` adjacent to every cycle
vertex `some j`. -/
def wheelFive : SimpleGraph (Option (Fin 5)) where
  Adj := fiveWheelAdj
  symm := fiveWheelAdj_symm
  loopless := fiveWheelAdj_loopless

/-- On the cycle vertices, `wheelFive` agrees with `cycleGraph 5`. -/
theorem wheelFive_adj_some_some {i j : Fin 5} :
    wheelFive.Adj (some i) (some j) ↔ (cycleGraph 5).Adj i j :=
  Iff.rfl

/-- The hub vertex `none` is adjacent to every cycle vertex in `wheelFive`. -/
theorem wheelFive_adj_hub (j : Fin 5) :
    wheelFive.Adj none (some j) := by
  change True
  trivial

/-- Adjacency in `wheelFive` is decidable. -/
instance instDecidableRelWheelFiveAdj : DecidableRel wheelFive.Adj :=
  fun u v ↦
    match u, v with
    | some i, some j => inferInstanceAs (Decidable ((cycleGraph 5).Adj i j))
    | none, some _ => inferInstanceAs (Decidable True)
    | some _, none => inferInstanceAs (Decidable True)
    | none, none => inferInstanceAs (Decidable False)

end

end SimpleGraph
