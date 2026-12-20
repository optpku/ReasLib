/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Computability.Reduce
public import Mathlib.Computability.Halting

/-!
# The halting predicate on denumerable types

Every denumerable type contains a recursively enumerable subset with
undecidable membership in the computability sense. A computable equivalence
with partial-recursive codes pulls back the predicate that a code terminates
on input zero. Recursive enumerability is preserved by this pullback, and a
computable membership predicate would give a decision procedure for halting
at zero.
-/

public section

set_option autoImplicit false

open Nat.Partrec (Code)

namespace Denumerable

/-- Every denumerable type has a recursively enumerable subset whose membership is not
computable. Such a subset is obtained by pulling back the halting predicate at input zero
along the computable equivalence with partial-recursive codes. -/
theorem exists_rePred_not_computablePred {α : Type*} [Denumerable α] :
    ∃ S : Set α, REPred (· ∈ S) ∧ ¬ ComputablePred (· ∈ S) := by
  let e : α ≃ Code := Denumerable.equiv₂ α Code
  let P : Code → Prop := fun c ↦ (c.eval 0).Dom
  let S : Set α := {a | P (e a)}
  have he : e.Computable := Computable.equiv₂ α Code
  have htransport : OneOneEquiv (P ∘ e) P := OneOneEquiv.of_equiv he
  refine ⟨S, ?_, ?_⟩
  · change REPred (P ∘ e)
    refine REPred.of_eq (((ComputablePred.halting_problem_re 0).comp he.1).dom_re) ?_
    intro a
    simp [P, Part.assert]
  · change ¬ ComputablePred (P ∘ e)
    intro hS
    exact ComputablePred.halting_problem 0 <|
      ComputablePred.computable_of_oneOneReducible htransport.2 hS

end Denumerable
