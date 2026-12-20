/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.Topology.Connected.Basic

/-!
# Connected open subsets of scheme fibers

`Scheme.Hom.HasConnectedFiberOpens` requires every nonempty open subset of every
scheme-theoretic fiber of a morphism to be connected. For a nonempty fiber this
is equivalent to irreducibility of its underlying topological space, since any
two disjoint nonempty opens would disconnect their union. Empty fibers satisfy
the condition vacuously.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- Every nonempty open of each fibre of a scheme morphism is connected. -/
def HasConnectedFiberOpens {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  ∀ (s : S) (U : (f.fiber s).Opens), U.1.Nonempty →
    _root_.IsConnected (U : Set (f.fiber s))

end AlgebraicGeometry.Scheme.Hom
