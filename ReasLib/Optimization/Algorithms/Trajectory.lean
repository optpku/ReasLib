module

@[expose] public section

namespace ReasLib.Optimization

universe u v

/-- A natural-indexed iterate sequence equipped with state that depends on the whole sequence. -/
def TrajectoryWithState {X : Type u} (State : (Nat → X) → Type v) : Type (max u v) :=
  Sigma State

namespace TrajectoryWithState

variable {X : Type u} {State : (Nat → X) → Type v}

/-- Form a trajectory from an iterate sequence and state indexed by that sequence. -/
def mk (iterates : Nat → X) (state : State iterates) : TrajectoryWithState State :=
  Sigma.mk iterates state

/-- The natural-indexed iterate sequence stored by a trajectory. -/
def iterates (A : TrajectoryWithState State) : Nat → X :=
  Sigma.fst A

/-- The trajectory's state, indexed by its stored iterate sequence. -/
def state (A : TrajectoryWithState State) : State A.iterates :=
  Sigma.snd A

/-- Evaluating a trajectory at a natural index returns its iterate at that index. -/
instance instCoeFun (State : (Nat → X) → Type v) :
    CoeFun (TrajectoryWithState State) (fun _ ↦ Nat → X) where
  coe := iterates

end TrajectoryWithState

end ReasLib.Optimization

end
