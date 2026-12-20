/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

/-!
# Optimization trajectories with dependent state

A `TrajectoryWithState` pairs a sequence of iterates indexed by natural
numbers with state whose type depends on the entire sequence. Evaluating
a trajectory at an index returns the corresponding iterate. The construction
supports algorithm invariants that refer to multiple iterates, as in the
active-set method for quadratic programming.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 9.
-/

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
