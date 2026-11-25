module

public import Mathlib.Computability.RE
public import Mathlib.GroupTheory.FreeGroup.Basic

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
