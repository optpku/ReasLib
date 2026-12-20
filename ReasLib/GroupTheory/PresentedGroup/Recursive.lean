/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Computability.RE
public import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Recursive group presentations

For a primitively codable type of generators, a signed word is a list
of generators paired with signs. `GroupPresentation.IsRecursive` says
that the signed words representing members of the relator set in the
free group form a recursively enumerable predicate.

## References

* Roger C. Lyndon and Paul E. Schupp, *Combinatorial Group Theory*, Chapter 2.
-/

@[expose] public section

universe u

namespace GroupPresentation

variable {X : Type u} [Primcodable X]

/-- A presentation on a primitively codable generator type `X` with relator set `R` is
recursive if the set of finite signed words whose image under `FreeGroup.mk` lies in `R`
is recursively enumerable. -/
def IsRecursive (R : Set (FreeGroup X)) : Prop :=
  REPred (fun L : List (X × Bool) ↦ FreeGroup.mk L ∈ R)

end GroupPresentation
